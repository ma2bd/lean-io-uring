/*
 * Reference C liburing parallel file copy (ceiling benchmark for M3).
 * Uses IORING_REGISTER_BUFFERS + pipelined READ_FIXED / WRITE_FIXED at configurable depth.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <liburing.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/stat.h>
#include <time.h>
#include <unistd.h>

typedef struct {
    int is_write;
    uint32_t slot;
    uint64_t off;
    uint32_t len;
    uint32_t done;
} req_t;

static uint64_t now_ns(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000ULL + (uint64_t)ts.tv_nsec;
}

int main(int argc, char **argv) {
    int depth = 32;
    uint32_t chunk = 65536;
    int direct = 0;
    const char *src_path = NULL;
    const char *dst_path = NULL;

    for (int i = 1; i < argc; i++) {
        if (strncmp(argv[i], "--depth=", 8) == 0) depth = atoi(argv[i] + 8);
        else if (strncmp(argv[i], "--chunk=", 8) == 0) chunk = (uint32_t)atoi(argv[i] + 8);
        else if (strcmp(argv[i], "--direct") == 0) direct = 1;
        else if (!src_path) src_path = argv[i];
        else dst_path = argv[i];
    }
    if (!src_path || !dst_path) {
        fprintf(stderr, "Usage: urcp_c [--depth=32] [--chunk=65536] [--direct] <src> <dst>\n");
        return 1;
    }

    uint64_t t0 = now_ns();

    int rflags = O_RDONLY | (direct ? O_DIRECT : 0);
    int wflags = O_WRONLY | O_CREAT | O_TRUNC | (direct ? O_DIRECT : 0);
    int src_fd = open(src_path, rflags);
    if (src_fd < 0) { perror("open src"); return 1; }
    struct stat st;
    if (fstat(src_fd, &st) < 0) { perror("fstat"); return 1; }
    uint64_t total_sz = (uint64_t)st.st_size;

    int dst_fd = open(dst_path, wflags, 0644);
    if (dst_fd < 0) { perror("open dst"); return 1; }
    if (ftruncate(dst_fd, (off_t)total_sz) < 0) { perror("ftruncate"); return 1; }

    struct io_uring ring;
    if (io_uring_queue_init((unsigned)(depth * 2), &ring, 0) < 0) {
        perror("io_uring_queue_init");
        return 1;
    }

    size_t arena_sz = (size_t)depth * (size_t)chunk;
    uint8_t *arena = mmap(NULL, arena_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (arena == MAP_FAILED) { perror("mmap"); return 1; }

    struct iovec *iovs = calloc((size_t)depth, sizeof(struct iovec));
    req_t *reqs = calloc((size_t)depth, sizeof(req_t));
    for (int i = 0; i < depth; i++) {
        iovs[i].iov_base = arena + (size_t)i * (size_t)chunk;
        iovs[i].iov_len = chunk;
    }
    if (io_uring_register_buffers(&ring, iovs, (unsigned)depth) < 0) {
        perror("io_uring_register_buffers");
        return 1;
    }

    uint64_t next_off = 0;
    int in_flight = 0;

    for (int i = 0; i < depth && next_off < total_sz; i++) {
        uint32_t want = (uint32_t)((total_sz - next_off < chunk) ? (total_sz - next_off) : chunk);
        reqs[i] = (req_t){ .is_write = 0, .slot = (uint32_t)i, .off = next_off, .len = want, .done = 0 };
        struct io_uring_sqe *sqe = io_uring_get_sqe(&ring);
        io_uring_prep_read_fixed(sqe, src_fd, iovs[i].iov_base, want, next_off, i);
        io_uring_sqe_set_data(sqe, &reqs[i]);
        next_off += want;
        in_flight++;
    }

    while (in_flight > 0) {
        int ret = io_uring_submit_and_wait(&ring, 1);
        if (ret < 0) { perror("submit_and_wait"); return 1; }

        struct io_uring_cqe *cqe;
        unsigned head;
        unsigned count = 0;
        io_uring_for_each_cqe(&ring, head, cqe) {
            count++;
            if (cqe->res < 0) {
                fprintf(stderr, "CQE error: %s\n", strerror(-cqe->res));
                return 1;
            }
            req_t *r = (req_t *)io_uring_cqe_get_data(cqe);
            r->done += (uint32_t)cqe->res;
            if (r->done < r->len) {
                struct io_uring_sqe *sqe = io_uring_get_sqe(&ring);
                uint8_t *buf = (uint8_t *)iovs[r->slot].iov_base + r->done;
                uint32_t rem = r->len - r->done;
                if (r->is_write)
                    io_uring_prep_write_fixed(sqe, dst_fd, buf, rem, r->off + r->done, (int)r->slot);
                else
                    io_uring_prep_read_fixed(sqe, src_fd, buf, rem, r->off + r->done, (int)r->slot);
                io_uring_sqe_set_data(sqe, r);
            } else if (!r->is_write) {
                r->is_write = 1;
                r->done = 0;
                struct io_uring_sqe *sqe = io_uring_get_sqe(&ring);
                io_uring_prep_write_fixed(sqe, dst_fd, iovs[r->slot].iov_base, r->len, r->off, (int)r->slot);
                io_uring_sqe_set_data(sqe, r);
            } else if (next_off < total_sz) {
                uint32_t want = (uint32_t)((total_sz - next_off < chunk) ? (total_sz - next_off) : chunk);
                r->is_write = 0;
                r->off = next_off;
                r->len = want;
                r->done = 0;
                struct io_uring_sqe *sqe = io_uring_get_sqe(&ring);
                io_uring_prep_read_fixed(sqe, src_fd, iovs[r->slot].iov_base, want, next_off, (int)r->slot);
                io_uring_sqe_set_data(sqe, r);
                next_off += want;
            } else {
                in_flight--;
            }
        }
        io_uring_cq_advance(&ring, count);
    }

    io_uring_unregister_buffers(&ring);
    io_uring_queue_exit(&ring);
    munmap(arena, arena_sz);
    free(iovs);
    free(reqs);
    close(src_fd);
    close(dst_fd);

    uint64_t t1 = now_ns();
    double ms = (double)(t1 - t0) / 1e6;
    double mibs = ((double)total_sz / 1048576.0) / ((double)(t1 - t0) / 1e9);
    printf("urcp_c depth=%d chunk=%u direct=%d bytes=%llu elapsed_ms=%.1f throughput_MiB_s=%.1f\n",
           depth, chunk, direct, (unsigned long long)total_sz, ms, mibs);
    return 0;
}
