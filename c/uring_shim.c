/*
 * Minimal Trusted Computing Base (TCB) C shim for lean-io-uring.
 *
 * Design principle:
 *   This file contains ZERO ring queue-management logic. It exposes only:
 *     1. Raw Linux syscalls: io_uring_setup, io_uring_enter, io_uring_register
 *     2. mmap / munmap lifecycle wrapped in Lean external classes (RawRing, RawRegion)
 *     3. C11 acquire/release atomic index loads & stores on shared ring memory
 *     4. Flat 64-byte SQE slot write and 16-byte CQE slot reads
 *     5. Minimal POSIX fd/socket setup helpers for file, pipe, and TCP demos
 *
 * All SPSC ring state transitions, modular index arithmetic, ownership tracking,
 * and batching live in Lean 4 (Uring/RingMem.lean, Uring/Region.lean, Uring/Core.lean).
 */

#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif

#include <lean/lean.h>

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __linux__

#include <arpa/inet.h>
#include <fcntl.h>
#include <linux/io_uring.h>
#include <netinet/in.h>
#include <netinet/tcp.h>
#include <pthread.h>
#include <signal.h>
#include <sys/eventfd.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <sys/syscall.h>
#include <sys/uio.h>
#include <unistd.h>

#ifndef __NR_io_uring_setup
#define __NR_io_uring_setup 425
#endif
#ifndef __NR_io_uring_enter
#define __NR_io_uring_enter 426
#endif
#ifndef __NR_io_uring_register
#define __NR_io_uring_register 427
#endif

static inline int sys_io_uring_setup(unsigned entries, struct io_uring_params *p) {
    return (int)syscall(__NR_io_uring_setup, entries, p);
}

static inline int sys_io_uring_enter(int fd, unsigned to_submit,
                                     unsigned min_complete, unsigned flags) {
    return (int)syscall(__NR_io_uring_enter, fd, to_submit, min_complete,
                        flags, NULL, 0);
}

static inline int sys_io_uring_register(int fd, unsigned opcode,
                                        const void *arg, unsigned nr_args) {
    return (int)syscall(__NR_io_uring_register, fd, opcode, arg, nr_args);
}

/* =========================================================================
 * 1. RawRing external class (mmap'd io_uring SQ/CQ rings)
 * ========================================================================= */

typedef struct {
    int ring_fd;
    _Atomic bool closed;
    pthread_t owner_tid;

    void *sq_ring_ptr;
    size_t sq_ring_sz;
    void *cq_ring_ptr;
    size_t cq_ring_sz;
    bool single_mmap;

    struct io_uring_sqe *sqes;
    size_t sqes_sz;

    _Atomic uint32_t *sq_head;
    _Atomic uint32_t *sq_tail;
    _Atomic uint32_t *sq_flags;
    uint32_t sq_entries;
    uint32_t sq_mask;

    _Atomic uint32_t *cq_head;
    _Atomic uint32_t *cq_tail;
    struct io_uring_cqe *cqes;
    uint32_t cq_entries;
    uint32_t cq_mask;

    uint32_t features;
    bool no_sqarray;
} raw_ring_t;

static lean_external_class *g_raw_ring_class = NULL;
static pthread_once_t g_raw_ring_once = PTHREAD_ONCE_INIT;

static inline bool ring_is_closed(const raw_ring_t *r) {
    return !r || atomic_load_explicit(&r->closed, memory_order_acquire);
}

static inline bool ring_is_owner(const raw_ring_t *r) {
    return r && pthread_equal(r->owner_tid, pthread_self());
}

static void raw_ring_unmap_and_close(raw_ring_t *r) {
    if (!r || atomic_exchange_explicit(&r->closed, true, memory_order_acq_rel)) return;
    r->sq_head = NULL;
    r->sq_tail = NULL;
    r->sq_flags = NULL;
    r->cq_head = NULL;
    r->cq_tail = NULL;
    r->cqes = NULL;
    if (r->sqes && r->sqes != MAP_FAILED) {
        munmap(r->sqes, r->sqes_sz);
        r->sqes = NULL;
    }
    if (r->cq_ring_ptr && r->cq_ring_ptr != MAP_FAILED && !r->single_mmap) {
        munmap(r->cq_ring_ptr, r->cq_ring_sz);
    }
    r->cq_ring_ptr = NULL;
    if (r->sq_ring_ptr && r->sq_ring_ptr != MAP_FAILED) {
        munmap(r->sq_ring_ptr, r->sq_ring_sz);
        r->sq_ring_ptr = NULL;
    }
    if (r->ring_fd >= 0) {
        close(r->ring_fd);
        r->ring_fd = -1;
    }
}

static void raw_ring_finalize(void *data) {
    raw_ring_t *r = (raw_ring_t *)data;
    raw_ring_unmap_and_close(r);
    free(r);
}

static void raw_ring_foreach(void *data, b_lean_obj_arg f) {
    (void)data;
    (void)f;
}

static void init_raw_ring_class(void) {
    g_raw_ring_class = lean_register_external_class(raw_ring_finalize, raw_ring_foreach);
}

static lean_external_class *get_raw_ring_class(void) {
    pthread_once(&g_raw_ring_once, init_raw_ring_class);
    return g_raw_ring_class;
}

static inline raw_ring_t *unbox_ring(b_lean_obj_arg obj) {
    return (raw_ring_t *)lean_get_external_data(obj);
}

LEAN_EXPORT lean_obj_res lean_uring_setup(uint32_t entries, uint32_t flags) {
    struct io_uring_params p;
    memset(&p, 0, sizeof(p));

    bool want_no_sqarray = true;
    p.flags = flags | IORING_SETUP_NO_SQARRAY;
    int fd = sys_io_uring_setup(entries, &p);
    if (fd < 0 && errno == EINVAL) {
        want_no_sqarray = false;
        memset(&p, 0, sizeof(p));
        p.flags = flags;
        fd = sys_io_uring_setup(entries, &p);
    }
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }

    if (!(p.features & IORING_FEAT_NODROP)) {
        close(fd);
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("io_uring kernel lacks IORING_FEAT_NODROP")));
    }

    raw_ring_t *r = (raw_ring_t *)calloc(1, sizeof(raw_ring_t));
    if (!r) {
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));
    }
    r->ring_fd = fd;
    atomic_init(&r->closed, false);
    r->owner_tid = pthread_self();
    r->features = p.features;
    r->no_sqarray = want_no_sqarray;

    size_t sq_sz = (size_t)p.sq_off.array + (size_t)p.sq_entries * sizeof(uint32_t);
    size_t cq_sz = (size_t)p.cq_off.cqes + (size_t)p.cq_entries * sizeof(struct io_uring_cqe);
    if (want_no_sqarray) {
        size_t min_sq = (size_t)p.sq_off.flags + sizeof(uint32_t);
        if (sq_sz < min_sq) sq_sz = min_sq;
    }

    r->single_mmap = (p.features & IORING_FEAT_SINGLE_MMAP) != 0;
    if (r->single_mmap) {
        if (cq_sz > sq_sz) sq_sz = cq_sz;
        cq_sz = sq_sz;
    }

    r->sq_ring_sz = sq_sz;
    r->cq_ring_sz = cq_sz;
    r->sq_ring_ptr = mmap(NULL, sq_sz, PROT_READ | PROT_WRITE,
                          MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQ_RING);
    if (r->sq_ring_ptr == MAP_FAILED) {
        int err = errno;
        r->sq_ring_ptr = NULL;
        raw_ring_finalize(r);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }

    if (r->single_mmap) {
        r->cq_ring_ptr = r->sq_ring_ptr;
    } else {
        r->cq_ring_ptr = mmap(NULL, cq_sz, PROT_READ | PROT_WRITE,
                              MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_CQ_RING);
        if (r->cq_ring_ptr == MAP_FAILED) {
            int err = errno;
            r->cq_ring_ptr = NULL;
            raw_ring_finalize(r);
            return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
        }
    }

    r->sqes_sz = (size_t)p.sq_entries * sizeof(struct io_uring_sqe);
    r->sqes = (struct io_uring_sqe *)mmap(NULL, r->sqes_sz, PROT_READ | PROT_WRITE,
                                          MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if (r->sqes == MAP_FAILED) {
        int err = errno;
        r->sqes = NULL;
        raw_ring_finalize(r);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }

    uint8_t *sq_base = (uint8_t *)r->sq_ring_ptr;
    uint8_t *cq_base = (uint8_t *)r->cq_ring_ptr;

    r->sq_head  = (_Atomic uint32_t *)(sq_base + p.sq_off.head);
    r->sq_tail  = (_Atomic uint32_t *)(sq_base + p.sq_off.tail);
    r->sq_flags = (_Atomic uint32_t *)(sq_base + p.sq_off.flags);
    r->sq_entries = *(uint32_t *)(sq_base + p.sq_off.ring_entries);
    r->sq_mask    = *(uint32_t *)(sq_base + p.sq_off.ring_mask);

    r->cq_head  = (_Atomic uint32_t *)(cq_base + p.cq_off.head);
    r->cq_tail  = (_Atomic uint32_t *)(cq_base + p.cq_off.tail);
    r->cqes     = (struct io_uring_cqe *)(cq_base + p.cq_off.cqes);
    r->cq_entries = *(uint32_t *)(cq_base + p.cq_off.ring_entries);
    r->cq_mask    = *(uint32_t *)(cq_base + p.cq_off.ring_mask);

    if (!want_no_sqarray) {
        uint32_t *sq_array = (uint32_t *)(sq_base + p.sq_off.array);
        for (uint32_t i = 0; i < r->sq_entries; i++) {
            sq_array[i] = i;
        }
    }

    lean_obj_res obj = lean_alloc_external(get_raw_ring_class(), r);
    return lean_io_result_mk_ok(obj);
}

LEAN_EXPORT lean_obj_res lean_uring_close(b_lean_obj_arg ring_obj) {
    raw_ring_unmap_and_close(unbox_ring(ring_obj));
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_uring_sq_entries(b_lean_obj_arg ring_obj) {
    return unbox_ring(ring_obj)->sq_entries;
}

LEAN_EXPORT uint32_t lean_uring_cq_entries(b_lean_obj_arg ring_obj) {
    return unbox_ring(ring_obj)->cq_entries;
}

LEAN_EXPORT uint32_t lean_uring_features(b_lean_obj_arg ring_obj) {
    return unbox_ring(ring_obj)->features;
}

LEAN_EXPORT uint8_t lean_uring_no_sqarray(b_lean_obj_arg ring_obj) {
    return unbox_ring(ring_obj)->no_sqarray ? 1 : 0;
}

LEAN_EXPORT uint32_t lean_uring_sq_load_head_acquire(b_lean_obj_arg ring_obj) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->sq_head) return 0;
    return atomic_load_explicit(r->sq_head, memory_order_acquire);
}

LEAN_EXPORT lean_obj_res lean_uring_sq_store_tail_release(b_lean_obj_arg ring_obj, uint32_t val) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !ring_is_owner(r) || !r->sq_tail) return lean_box(0);
    atomic_store_explicit(r->sq_tail, val, memory_order_release);
    return lean_box(0);
}

/* Full store-load memory barrier (`smp_mb`) required between `store(sq_tail)` and
 * `load(sq_flags)` in `IORING_SETUP_SQPOLL` mode (Dekker wakeup protocol, T11a/T11b). */
LEAN_EXPORT lean_obj_res lean_uring_full_fence(b_lean_obj_arg ring_obj) {
    (void)ring_obj;
    atomic_thread_fence(memory_order_seq_cst);
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_uring_sq_load_flags_acquire(b_lean_obj_arg ring_obj) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->sq_flags) return 0;
    return atomic_load_explicit(r->sq_flags, memory_order_acquire);
}

LEAN_EXPORT uint32_t lean_uring_cq_load_tail_acquire(b_lean_obj_arg ring_obj) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->cq_tail) return 0;
    return atomic_load_explicit(r->cq_tail, memory_order_acquire);
}

LEAN_EXPORT lean_obj_res lean_uring_cq_store_head_release(b_lean_obj_arg ring_obj, uint32_t val) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !ring_is_owner(r) || !r->cq_head) return lean_box(0);
    atomic_store_explicit(r->cq_head, val, memory_order_release);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_uring_write_sqe(
    b_lean_obj_arg ring_obj,
    uint32_t slot_idx,
    uint8_t opcode,
    uint8_t flags,
    uint16_t ioprio,
    uint32_t fd_bits,
    uint64_t off,
    uint64_t addr,
    uint32_t len,
    uint32_t op_flags,
    uint64_t user_data,
    uint16_t buf_index,
    uint32_t file_index
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !ring_is_owner(r) || !r->sqes) return lean_box(0);
    struct io_uring_sqe *sqe = &r->sqes[slot_idx & r->sq_mask];
    memset(sqe, 0, sizeof(*sqe));
    sqe->opcode     = opcode;
    sqe->flags      = flags;
    sqe->ioprio     = ioprio;
    sqe->fd         = (int32_t)fd_bits;
    sqe->off        = off;
    sqe->addr       = addr;
    sqe->len        = len;
    sqe->rw_flags   = op_flags;
    sqe->user_data  = user_data;
    sqe->buf_index  = buf_index;
    sqe->file_index = file_index;
    return lean_box(0);
}

LEAN_EXPORT uint64_t lean_uring_cqe_user_data(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->cqes) return 0;
    return r->cqes[slot_idx & r->cq_mask].user_data;
}

LEAN_EXPORT uint32_t lean_uring_cqe_res_bits(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->cqes) return 0;
    return (uint32_t)r->cqes[slot_idx & r->cq_mask].res;
}

LEAN_EXPORT uint32_t lean_uring_cqe_flags(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || !r->cqes) return 0;
    return r->cqes[slot_idx & r->cq_mask].flags;
}

LEAN_EXPORT lean_obj_res lean_uring_enter(
    b_lean_obj_arg ring_obj,
    uint32_t to_submit,
    uint32_t min_complete,
    uint32_t flags
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r)) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    if (!ring_is_owner(r)) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("SPSC violation: io_uring_enter called from non-owner OS thread")));
    }
    int ret;
    do {
        ret = sys_io_uring_enter(r->ring_fd, to_submit, min_complete, flags);
    } while (ret < 0 && errno == EINTR);
    if (ret < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)ret));
}

/* =========================================================================
 * 2. RawRegion external class (page-aligned pinned fixed-buffer arena)
 * ========================================================================= */

typedef struct {
    uint8_t *base;
    size_t total_sz;
    uint32_t slot_count;
    uint32_t slot_size;
    bool freed;
} raw_region_t;

static lean_external_class *g_raw_region_class = NULL;
static pthread_once_t g_raw_region_once = PTHREAD_ONCE_INIT;

static void raw_region_unmap(raw_region_t *reg) {
    if (!reg || reg->freed) return;
    reg->freed = true;
    if (reg->base && reg->base != MAP_FAILED) {
        munmap(reg->base, reg->total_sz);
        reg->base = NULL;
    }
}

static void raw_region_finalize(void *data) {
    raw_region_t *reg = (raw_region_t *)data;
    raw_region_unmap(reg);
    free(reg);
}

static void raw_region_foreach(void *data, b_lean_obj_arg f) {
    (void)data;
    (void)f;
}

static void init_raw_region_class(void) {
    g_raw_region_class = lean_register_external_class(raw_region_finalize, raw_region_foreach);
}

static lean_external_class *get_raw_region_class(void) {
    pthread_once(&g_raw_region_once, init_raw_region_class);
    return g_raw_region_class;
}

static inline raw_region_t *unbox_region(b_lean_obj_arg obj) {
    return (raw_region_t *)lean_get_external_data(obj);
}

LEAN_EXPORT lean_obj_res lean_uring_region_alloc(uint32_t slot_count, uint32_t slot_size) {
    if (slot_count == 0 || slot_size == 0 || (size_t)slot_count > SIZE_MAX / (size_t)slot_size) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    size_t total_sz = (size_t)slot_count * (size_t)slot_size;
    void *ptr = mmap(NULL, total_sz, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ptr == MAP_FAILED) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
#ifdef MADV_DONTFORK
    (void)madvise(ptr, total_sz, MADV_DONTFORK);
#endif
    raw_region_t *reg = (raw_region_t *)calloc(1, sizeof(raw_region_t));
    if (!reg) {
        munmap(ptr, total_sz);
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));
    }
    reg->base = (uint8_t *)ptr;
    reg->total_sz = total_sz;
    reg->slot_count = slot_count;
    reg->slot_size = slot_size;
    reg->freed = false;
    return lean_io_result_mk_ok(lean_alloc_external(get_raw_region_class(), reg));
}

LEAN_EXPORT lean_obj_res lean_uring_region_free(b_lean_obj_arg reg_obj) {
    raw_region_unmap(unbox_region(reg_obj));
    return lean_box(0);
}

LEAN_EXPORT uint64_t lean_uring_region_slot_addr(b_lean_obj_arg reg_obj, uint32_t slot_idx) {
    raw_region_t *reg = unbox_region(reg_obj);
    if (reg->freed || slot_idx >= reg->slot_count) return 0;
    return (uint64_t)(uintptr_t)(reg->base + (size_t)slot_idx * (size_t)reg->slot_size);
}

LEAN_EXPORT lean_obj_res lean_uring_region_write_bytes(
    b_lean_obj_arg reg_obj,
    uint32_t slot_idx,
    uint32_t offset,
    b_lean_obj_arg byte_arr
) {
    raw_region_t *reg = unbox_region(reg_obj);
    size_t len = lean_sarray_size(byte_arr);
    if (reg->freed || slot_idx >= reg->slot_count ||
        offset > reg->slot_size || len > (size_t)reg->slot_size - (size_t)offset) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    uint8_t *dst = reg->base + (size_t)slot_idx * (size_t)reg->slot_size + (size_t)offset;
    const uint8_t *src = lean_sarray_cptr(byte_arr);
    if (len > 0) memcpy(dst, src, len);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_region_read_bytes(
    b_lean_obj_arg reg_obj,
    uint32_t slot_idx,
    uint32_t offset,
    uint32_t len
) {
    raw_region_t *reg = unbox_region(reg_obj);
    if (reg->freed || slot_idx >= reg->slot_count ||
        offset > reg->slot_size || (size_t)len > (size_t)reg->slot_size - (size_t)offset) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    lean_obj_res arr = lean_alloc_sarray(1, (size_t)len, (size_t)len);
    uint8_t *dst = lean_sarray_cptr(arr);
    const uint8_t *src = reg->base + (size_t)slot_idx * (size_t)reg->slot_size + (size_t)offset;
    if (len > 0) memcpy(dst, src, (size_t)len);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res lean_uring_region_zero_bytes(
    b_lean_obj_arg reg_obj,
    uint32_t slot_idx,
    uint32_t offset,
    uint32_t len
) {
    raw_region_t *reg = unbox_region(reg_obj);
    if (reg->freed || slot_idx >= reg->slot_count ||
        offset > reg->slot_size || (size_t)len > (size_t)reg->slot_size - (size_t)offset) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    uint8_t *dst = reg->base + (size_t)slot_idx * (size_t)reg->slot_size + (size_t)offset;
    if (len > 0) memset(dst, 0, (size_t)len);
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_register_buffers(
    b_lean_obj_arg ring_obj,
    b_lean_obj_arg reg_obj
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    raw_region_t *reg = unbox_region(reg_obj);
    if (ring_is_closed(r) || reg->freed) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    struct iovec *iovs = (struct iovec *)calloc(reg->slot_count, sizeof(struct iovec));
    if (!iovs) {
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));
    }
    for (uint32_t i = 0; i < reg->slot_count; i++) {
        iovs[i].iov_base = reg->base + (size_t)i * (size_t)reg->slot_size;
        iovs[i].iov_len = (size_t)reg->slot_size;
    }
    int ret = sys_io_uring_register(r->ring_fd, IORING_REGISTER_BUFFERS, iovs, reg->slot_count);
    int err = errno;
    free(iovs);
    if (ret < 0) {
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_unregister_buffers(b_lean_obj_arg ring_obj) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r)) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    if (!ring_is_owner(r)) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("SPSC violation: io_uring_enter called from non-owner OS thread")));
    }
    int ret = sys_io_uring_register(r->ring_fd, IORING_UNREGISTER_BUFFERS, NULL, 0);
    if (ret < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Register a fixed file descriptor table (`IORING_REGISTER_FILES`) from a Lean `Array UInt32`. */
LEAN_EXPORT lean_obj_res lean_uring_register_files(
    b_lean_obj_arg ring_obj,
    b_lean_obj_arg fd_arr_obj
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r)) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    if (!ring_is_owner(r)) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("SPSC violation: io_uring_enter called from non-owner OS thread")));
    }
    size_t n = lean_array_size(fd_arr_obj);
    if (n == 0) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    int32_t *fds = (int32_t *)malloc(n * sizeof(int32_t));
    if (!fds) {
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));
    }
    for (size_t i = 0; i < n; i++) {
        fds[i] = (int32_t)lean_unbox_uint32(lean_array_get_core(fd_arr_obj, i));
    }
    int ret = sys_io_uring_register(r->ring_fd, IORING_REGISTER_FILES, fds, (unsigned)n);
    int err = errno;
    free(fds);
    if (ret < 0) {
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_unregister_files(b_lean_obj_arg ring_obj) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r)) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    if (!ring_is_owner(r)) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("SPSC violation: io_uring_enter called from non-owner OS thread")));
    }
    int ret = sys_io_uring_register(r->ring_fd, IORING_UNREGISTER_FILES, NULL, 0);
    if (ret < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Configure kernel auto-allocation range for `IORING_FILE_INDEX_ALLOC` direct descriptors. */
LEAN_EXPORT lean_obj_res lean_uring_register_file_alloc_range(
    b_lean_obj_arg ring_obj,
    uint32_t off,
    uint32_t len
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r)) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, NULL));
    }
    if (!ring_is_owner(r)) {
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("SPSC violation: io_uring_enter called from non-owner OS thread")));
    }
    struct io_uring_file_index_range range;
    memset(&range, 0, sizeof(range));
    range.off = off;
    range.len = len;
    int ret = sys_io_uring_register(r->ring_fd, IORING_REGISTER_FILE_ALLOC_RANGE, &range, 0);
    if (ret < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* =========================================================================
 * 2b. RawBufRing external class (IORING_REGISTER_PBUF_RING provided buffers)
 * ========================================================================= */

typedef struct {
    struct io_uring_buf_ring *br;
    size_t ring_sz;
    uint8_t *data;
    size_t data_sz;
    uint32_t entries;
    uint32_t mask;
    uint32_t buf_size;
    uint16_t bgid;
    uint16_t tail;
    bool freed;
    lean_obj_arg ring_obj;
} raw_buf_ring_t;

static lean_external_class *g_raw_buf_ring_class = NULL;
static pthread_once_t g_raw_buf_ring_once = PTHREAD_ONCE_INIT;

static void raw_buf_ring_unregister(raw_ring_t *r, raw_buf_ring_t *b) {
    if (!b || b->freed || ring_is_closed(r)) return;
    struct io_uring_buf_reg unreg;
    memset(&unreg, 0, sizeof(unreg));
    unreg.bgid = b->bgid;
    sys_io_uring_register(r->ring_fd, IORING_UNREGISTER_PBUF_RING, &unreg, 1);
}

static void raw_buf_ring_unmap(raw_buf_ring_t *b) {
    if (!b || b->freed) return;
    b->freed = true;
    if (b->data && b->data != MAP_FAILED) {
        munmap(b->data, b->data_sz);
        b->data = NULL;
    }
    if (b->br && b->br != MAP_FAILED) {
        munmap(b->br, b->ring_sz);
        b->br = NULL;
    }
}

static void raw_buf_ring_finalize(void *data) {
    raw_buf_ring_t *b = (raw_buf_ring_t *)data;
    if (b->ring_obj) {
        raw_buf_ring_unregister(unbox_ring(b->ring_obj), b);
    }
    raw_buf_ring_unmap(b);
    if (b->ring_obj) {
        lean_dec(b->ring_obj);
        b->ring_obj = NULL;
    }
    free(b);
}

static void raw_buf_ring_foreach(void *data, b_lean_obj_arg f) {
    raw_buf_ring_t *b = (raw_buf_ring_t *)data;
    if (b && b->ring_obj) {
        lean_inc(f);
        lean_inc(b->ring_obj);
        lean_apply_1(f, b->ring_obj);
    }
}

static void init_raw_buf_ring_class(void) {
    g_raw_buf_ring_class = lean_register_external_class(raw_buf_ring_finalize, raw_buf_ring_foreach);
}

static lean_external_class *get_raw_buf_ring_class(void) {
    pthread_once(&g_raw_buf_ring_once, init_raw_buf_ring_class);
    return g_raw_buf_ring_class;
}

static inline raw_buf_ring_t *unbox_buf_ring(b_lean_obj_arg obj) {
    return (raw_buf_ring_t *)lean_get_external_data(obj);
}

LEAN_EXPORT lean_obj_res lean_uring_buf_ring_create(
    b_lean_obj_arg ring_obj,
    uint32_t entries,
    uint32_t buf_size,
    uint16_t bgid
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (ring_is_closed(r) || entries == 0 || (entries & (entries - 1)) != 0 || entries > 32768 ||
        buf_size == 0 || (size_t)entries > SIZE_MAX / (size_t)buf_size) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    size_t ring_sz = (size_t)entries * sizeof(struct io_uring_buf);
    if (ring_sz < 4096) ring_sz = 4096;
    void *ring_ptr = mmap(NULL, ring_sz, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (ring_ptr == MAP_FAILED) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
#ifdef MADV_DONTFORK
    (void)madvise(ring_ptr, ring_sz, MADV_DONTFORK);
#endif

    size_t data_sz = (size_t)entries * (size_t)buf_size;
    void *data_ptr = mmap(NULL, data_sz, PROT_READ | PROT_WRITE,
                          MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
    if (data_ptr == MAP_FAILED) {
        int err = errno;
        munmap(ring_ptr, ring_sz);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
#ifdef MADV_DONTFORK
    (void)madvise(data_ptr, data_sz, MADV_DONTFORK);
#endif

    struct io_uring_buf_reg reg;
    memset(&reg, 0, sizeof(reg));
    reg.ring_addr = (uint64_t)(uintptr_t)ring_ptr;
    reg.ring_entries = entries;
    reg.bgid = bgid;

    int ret = sys_io_uring_register(r->ring_fd, IORING_REGISTER_PBUF_RING, &reg, 1);
    if (ret < 0) {
        int err = errno;
        munmap(data_ptr, data_sz);
        munmap(ring_ptr, ring_sz);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }

    raw_buf_ring_t *b = (raw_buf_ring_t *)calloc(1, sizeof(raw_buf_ring_t));
    if (!b) {
        struct io_uring_buf_reg unreg;
        memset(&unreg, 0, sizeof(unreg));
        unreg.bgid = bgid;
        sys_io_uring_register(r->ring_fd, IORING_UNREGISTER_PBUF_RING, &unreg, 1);
        munmap(data_ptr, data_sz);
        munmap(ring_ptr, ring_sz);
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, NULL));
    }
    b->br = (struct io_uring_buf_ring *)ring_ptr;
    b->ring_sz = ring_sz;
    b->data = (uint8_t *)data_ptr;
    b->data_sz = data_sz;
    b->entries = entries;
    b->mask = entries - 1;
    b->buf_size = buf_size;
    b->bgid = bgid;
    b->tail = (uint16_t)entries;
    b->freed = false;
    lean_inc(ring_obj);
    b->ring_obj = ring_obj;

    for (uint32_t i = 0; i < entries; i++) {
        b->br->bufs[i].addr = (uint64_t)(uintptr_t)(b->data + (size_t)i * (size_t)buf_size);
        b->br->bufs[i].len  = buf_size;
        b->br->bufs[i].bid  = (uint16_t)i;
    }
    _Atomic uint16_t *tail_ptr = (_Atomic uint16_t *)&b->br->tail;
    atomic_store_explicit(tail_ptr, b->tail, memory_order_release);

    return lean_io_result_mk_ok(lean_alloc_external(get_raw_buf_ring_class(), b));
}

LEAN_EXPORT lean_obj_res lean_uring_buf_ring_read(
    b_lean_obj_arg br_obj,
    uint16_t bid,
    uint32_t len
) {
    raw_buf_ring_t *b = unbox_buf_ring(br_obj);
    if (b->freed || (uint32_t)bid >= b->entries || len > b->buf_size) {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }
    lean_obj_res arr = lean_alloc_sarray(1, (size_t)len, (size_t)len);
    uint8_t *dst = lean_sarray_cptr(arr);
    const uint8_t *src = b->data + (size_t)bid * (size_t)b->buf_size;
    if (len > 0) memcpy(dst, src, (size_t)len);
    return lean_io_result_mk_ok(arr);
}

LEAN_EXPORT lean_obj_res lean_uring_buf_ring_recycle(
    b_lean_obj_arg br_obj,
    uint16_t bid
) {
    raw_buf_ring_t *b = unbox_buf_ring(br_obj);
    if (b->freed || (uint32_t)bid >= b->entries) return lean_box(0);
    uint32_t idx = (uint32_t)b->tail & b->mask;
    b->br->bufs[idx].addr = (uint64_t)(uintptr_t)(b->data + (size_t)bid * (size_t)b->buf_size);
    b->br->bufs[idx].len  = b->buf_size;
    b->br->bufs[idx].bid  = bid;
    b->tail = (uint16_t)(b->tail + 1);
    _Atomic uint16_t *tail_ptr = (_Atomic uint16_t *)&b->br->tail;
    atomic_store_explicit(tail_ptr, b->tail, memory_order_release);
    return lean_box(0);
}

LEAN_EXPORT lean_obj_res lean_uring_buf_ring_destroy(
    b_lean_obj_arg ring_obj,
    b_lean_obj_arg br_obj
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    raw_buf_ring_t *b = unbox_buf_ring(br_obj);
    raw_buf_ring_unregister(r, b);
    raw_buf_ring_unmap(b);
    if (b->ring_obj) {
        lean_dec(b->ring_obj);
        b->ring_obj = NULL;
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Translate portable OpenFlags bitmask into native Linux O_* flags for IORING_OP_OPENAT. */
LEAN_EXPORT uint32_t lean_uring_native_open_flags(uint32_t portable_flags) {
    int flags = (portable_flags & (1U << 5)) ? 0 : O_CLOEXEC;
    uint32_t acc = portable_flags & 3U;
    if (acc == 0) flags |= O_RDONLY;
    else if (acc == 1) flags |= O_WRONLY;
    else flags |= O_RDWR;
    if (portable_flags & (1U << 2)) flags |= O_CREAT;
    if (portable_flags & (1U << 3)) flags |= O_TRUNC;
    if (portable_flags & (1U << 4)) flags |= O_DIRECT;
    if (portable_flags & (1U << 6)) flags |= O_DSYNC;
    return (uint32_t)flags;
}

/* =========================================================================
 * 3. Minimal POSIX fd / pipe / loopback TCP helpers for M1-M3
 * ========================================================================= */

/* Portable open flag bits defined in Uring/FFI.lean:
 *   bit 0: O_WRONLY, bit 1: O_RDWR, bit 2: O_CREAT, bit 3: O_TRUNC, bit 4: O_DIRECT
 *   (bits 0..1 == 0 => O_RDONLY)
 */
LEAN_EXPORT lean_obj_res lean_uring_open_file(
    b_lean_obj_arg path_obj,
    uint32_t portable_flags,
    uint32_t mode
) {
    const char *path = lean_string_cstr(path_obj);
    int flags = O_CLOEXEC;
    uint32_t acc = portable_flags & 3U;
    if (acc == 0) flags |= O_RDONLY;
    else if (acc == 1) flags |= O_WRONLY;
    else flags |= O_RDWR;
    if (portable_flags & (1U << 2)) flags |= O_CREAT;
    if (portable_flags & (1U << 3)) flags |= O_TRUNC;
    if (portable_flags & (1U << 4)) flags |= O_DIRECT;
    if (portable_flags & (1U << 6)) flags |= O_DSYNC;

    int fd = open(path, flags, (mode_t)mode);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, path_obj));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lean_uring_file_size(uint32_t fd_bits) {
    struct stat st;
    if (fstat((int32_t)fd_bits, &st) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box_uint64((uint64_t)st.st_size));
}

LEAN_EXPORT lean_obj_res lean_uring_ftruncate(uint32_t fd_bits, uint64_t size) {
    if (ftruncate((int32_t)fd_bits, (off_t)size) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_fallocate(uint32_t fd_bits, uint64_t offset, uint64_t len) {
    if (fallocate((int32_t)fd_bits, 0, (off_t)offset, (off_t)len) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_close_fd(uint32_t fd_bits) {
    if (close((int32_t)fd_bits) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Returns (read_fd_bits, write_fd_bits) packed into UInt64: (read_fd << 32) | write_fd */
LEAN_EXPORT lean_obj_res lean_uring_pipe(uint32_t unused) {
    (void)unused;
    int fds[2];
    if (pipe2(fds, O_CLOEXEC) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    uint64_t packed = (((uint64_t)(uint32_t)fds[0]) << 32) | ((uint64_t)(uint32_t)fds[1]);
    return lean_io_result_mk_ok(lean_box_uint64(packed));
}

/* Returns (listen_fd_bits << 32) | bound_port */
LEAN_EXPORT lean_obj_res lean_uring_tcp_listen(uint16_t port, uint32_t backlog) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    int opt = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
    setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &opt, sizeof(opt));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons(port);

    if (bind(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    if (listen(fd, (int)backlog) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    socklen_t alen = sizeof(addr);
    if (getsockname(fd, (struct sockaddr *)&addr, &alen) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    uint16_t bound_port = ntohs(addr.sin_port);
    uint64_t packed = (((uint64_t)(uint32_t)fd) << 32) | (uint64_t)bound_port;
    return lean_io_result_mk_ok(lean_box_uint64(packed));
}

LEAN_EXPORT lean_obj_res lean_uring_tcp_connect_loopback(uint16_t port) {
    int fd = socket(AF_INET, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    int opt = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &opt, sizeof(opt));

    struct sockaddr_in addr;
    memset(&addr, 0, sizeof(addr));
    addr.sin_family = AF_INET;
    addr.sin_addr.s_addr = htonl(INADDR_LOOPBACK);
    addr.sin_port = htons(port);

    if (connect(fd, (struct sockaddr *)&addr, sizeof(addr)) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* Bind & listen on an IPv4 or IPv6 numeric address (`"127.0.0.1"`, `"0.0.0.0"`, `"::1"`, `"::"`).
 * Returns (listen_fd_bits << 32) | bound_port. */
LEAN_EXPORT lean_obj_res lean_uring_tcp_listen_addr(b_lean_obj_arg host_obj, uint16_t port, uint32_t backlog) {
    const char *host = lean_string_cstr(host_obj);
    struct sockaddr_storage ss;
    memset(&ss, 0, sizeof(ss));
    socklen_t ss_len = 0;
    int family = AF_INET;

    struct sockaddr_in *sin4 = (struct sockaddr_in *)&ss;
    struct sockaddr_in6 *sin6 = (struct sockaddr_in6 *)&ss;
    if (inet_pton(AF_INET, host, &sin4->sin_addr) == 1) {
        family = AF_INET;
        sin4->sin_family = AF_INET;
        sin4->sin_port = htons(port);
        ss_len = (socklen_t)sizeof(struct sockaddr_in);
    } else if (inet_pton(AF_INET6, host, &sin6->sin6_addr) == 1) {
        family = AF_INET6;
        sin6->sin6_family = AF_INET6;
        sin6->sin6_port = htons(port);
        ss_len = (socklen_t)sizeof(struct sockaddr_in6);
    } else {
        return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
    }

    int fd = socket(family, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    int opt = 1;
    setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &opt, sizeof(opt));
    setsockopt(fd, SOL_SOCKET, SO_REUSEPORT, &opt, sizeof(opt));
    if (family == AF_INET6) {
        int v6only = (strcmp(host, "::") == 0) ? 0 : 1;
        setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &v6only, sizeof(v6only));
    }
    if (bind(fd, (struct sockaddr *)&ss, ss_len) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    if (listen(fd, (int)backlog) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    socklen_t alen = ss_len;
    if (getsockname(fd, (struct sockaddr *)&ss, &alen) < 0) {
        int err = errno;
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    uint16_t bound_port = (family == AF_INET) ? ntohs(sin4->sin_port) : ntohs(sin6->sin6_port);
    uint64_t packed = (((uint64_t)(uint32_t)fd) << 32) | (uint64_t)bound_port;
    return lean_io_result_mk_ok(lean_box_uint64(packed));
}

/* Create an unconnected IPv4 or IPv6 TCP socket (ready for async IORING_OP_CONNECT). */
LEAN_EXPORT lean_obj_res lean_uring_tcp_socket(uint8_t is_ipv6) {
    int family = is_ipv6 ? AF_INET6 : AF_INET;
    int fd = socket(family, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    int opt = 1;
    setsockopt(fd, IPPROTO_TCP, TCP_NODELAY, &opt, sizeof(opt));
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

/* Encode a numeric IPv4 or IPv6 host + port into a raw `struct sockaddr_in` (16B)
 * or `struct sockaddr_in6` (28B) ByteArray for `IORING_OP_CONNECT`. */
LEAN_EXPORT lean_obj_res lean_uring_encode_sockaddr(b_lean_obj_arg host_obj, uint16_t port) {
    const char *host = lean_string_cstr(host_obj);
    struct sockaddr_in sin4;
    memset(&sin4, 0, sizeof(sin4));
    if (inet_pton(AF_INET, host, &sin4.sin_addr) == 1) {
        sin4.sin_family = AF_INET;
        sin4.sin_port = htons(port);
        lean_obj_res arr = lean_alloc_sarray(1, sizeof(sin4), sizeof(sin4));
        memcpy(lean_sarray_cptr(arr), &sin4, sizeof(sin4));
        return lean_io_result_mk_ok(arr);
    }
    struct sockaddr_in6 sin6;
    memset(&sin6, 0, sizeof(sin6));
    if (inet_pton(AF_INET6, host, &sin6.sin6_addr) == 1) {
        sin6.sin6_family = AF_INET6;
        sin6.sin6_port = htons(port);
        lean_obj_res arr = lean_alloc_sarray(1, sizeof(sin6), sizeof(sin6));
        memcpy(lean_sarray_cptr(arr), &sin6, sizeof(sin6));
        return lean_io_result_mk_ok(arr);
    }
    return lean_io_result_mk_error(lean_decode_io_error(EINVAL, NULL));
}

/* eventfd helpers for waking a dedicated io_uring reactor thread from Lean worker threads */
LEAN_EXPORT lean_obj_res lean_uring_eventfd_create(uint32_t unused) {
    (void)unused;
    int fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)fd));
}

LEAN_EXPORT lean_obj_res lean_uring_eventfd_signal(uint32_t fd_bits) {
    uint64_t one = 1;
    ssize_t ret = write((int32_t)fd_bits, &one, sizeof(one));
    if (ret < 0 && errno != EAGAIN) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT uint64_t lean_uring_current_tid(uint32_t unused) {
    (void)unused;
    return (uint64_t)(uintptr_t)pthread_self();
}

LEAN_EXPORT lean_obj_res lean_uring_set_tcp_nodelay(uint32_t fd_bits, uint8_t enable) {
    int opt = enable ? 1 : 0;
    if (setsockopt((int32_t)fd_bits, IPPROTO_TCP, TCP_NODELAY, &opt, sizeof(opt)) < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

LEAN_EXPORT lean_obj_res lean_uring_ignore_sigpipe(uint32_t unused) {
    (void)unused;
    if (signal(SIGPIPE, SIG_IGN) == SIG_ERR) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    return lean_io_result_mk_ok(lean_box(0));
}

/* Process-wide async-signal-safe eventfd woken by SIGTERM / SIGINT from ANY OS thread
 * (including Lean 4 runtime background worker threads spawned before `main`). */
static _Atomic int g_term_eventfd = -1;
static pthread_mutex_t g_term_lock = PTHREAD_MUTEX_INITIALIZER;
static bool g_term_installed = false;

static void lean_uring_term_signal_handler(int sig) {
    (void)sig;
    int fd = atomic_load_explicit(&g_term_eventfd, memory_order_relaxed);
    if (fd >= 0) {
        int saved_errno = errno;
        uint64_t one = 1;
        ssize_t r = write(fd, &one, sizeof(one));
        (void)r;
        errno = saved_errno;
    }
}

/* Install an async-signal-safe SIGTERM/SIGINT handler that wakes an internal eventfd and
 * return a close-on-exec dup'd fd suitable for `IORING_OP_READ` (8B or 128B buffer).
 * Unlike signalfd(2)+pthread_sigmask, this works reliably even when Lean 4's runtime has
 * already spawned background worker threads before `main`. */
LEAN_EXPORT lean_obj_res lean_uring_signalfd_term_int(uint32_t unused) {
    (void)unused;
    pthread_mutex_lock(&g_term_lock);
    int master_fd = atomic_load_explicit(&g_term_eventfd, memory_order_relaxed);
    if (master_fd < 0) {
        master_fd = eventfd(0, EFD_CLOEXEC | EFD_NONBLOCK);
        if (master_fd < 0) {
            int err = errno;
            pthread_mutex_unlock(&g_term_lock);
            return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
        }
        atomic_store_explicit(&g_term_eventfd, master_fd, memory_order_release);
    }
    if (!g_term_installed) {
        struct sigaction sa;
        memset(&sa, 0, sizeof(sa));
        sa.sa_handler = lean_uring_term_signal_handler;
        sigemptyset(&sa.sa_mask);
        sa.sa_flags = SA_RESTART;
        if (sigaction(SIGTERM, &sa, NULL) < 0 || sigaction(SIGINT, &sa, NULL) < 0) {
            int err = errno;
            pthread_mutex_unlock(&g_term_lock);
            return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
        }
        g_term_installed = true;
    }
    /* Drain any stale count so a freshly created reactor starts clean. */
    uint64_t stale = 0;
    ssize_t dr = read(master_fd, &stale, sizeof(stale));
    (void)dr;
    int dup_fd = fcntl(master_fd, F_DUPFD_CLOEXEC, 0);
    if (dup_fd < 0) {
        int err = errno;
        pthread_mutex_unlock(&g_term_lock);
        return lean_io_result_mk_error(lean_decode_io_error(err, NULL));
    }
    pthread_mutex_unlock(&g_term_lock);
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)dup_fd));
}

#else /* Non-Linux stub (allows Lean library & proofs to compile on macOS) */

static lean_obj_res linux_only_err(void) {
    return lean_io_result_mk_error(
        lean_mk_io_user_error(lean_mk_string("io_uring is only supported on Linux")));
}

LEAN_EXPORT lean_obj_res lean_uring_setup(uint32_t a, uint32_t b) { (void)a; (void)b; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_close(b_lean_obj_arg r) { (void)r; return lean_box(0); }
LEAN_EXPORT uint32_t lean_uring_sq_entries(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_cq_entries(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_features(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint8_t lean_uring_no_sqarray(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_sq_load_head_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_sq_store_tail_release(b_lean_obj_arg r, uint32_t v) { (void)r; (void)v; return lean_box(0); }
LEAN_EXPORT lean_obj_res lean_uring_full_fence(b_lean_obj_arg r) { (void)r; return lean_box(0); }
LEAN_EXPORT uint32_t lean_uring_sq_load_flags_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_cq_load_tail_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_cq_store_head_release(b_lean_obj_arg r, uint32_t v) { (void)r; (void)v; return lean_box(0); }
LEAN_EXPORT lean_obj_res lean_uring_write_sqe(
    b_lean_obj_arg r, uint32_t s, uint8_t op, uint8_t fl, uint16_t ip,
    uint32_t fd, uint64_t off, uint64_t addr, uint32_t len, uint32_t ofl,
    uint64_t ud, uint16_t bi, uint32_t fi) {
    (void)r; (void)s; (void)op; (void)fl; (void)ip; (void)fd;
    (void)off; (void)addr; (void)len; (void)ofl; (void)ud; (void)bi; (void)fi;
    return lean_box(0);
}
LEAN_EXPORT uint64_t lean_uring_cqe_user_data(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT uint32_t lean_uring_cqe_res_bits(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT uint32_t lean_uring_cqe_flags(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_enter(b_lean_obj_arg r, uint32_t a, uint32_t b, uint32_t c) {
    (void)r; (void)a; (void)b; (void)c; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_region_alloc(uint32_t a, uint32_t b) { (void)a; (void)b; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_region_free(b_lean_obj_arg r) { (void)r; return lean_box(0); }
LEAN_EXPORT uint64_t lean_uring_region_slot_addr(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_region_write_bytes(b_lean_obj_arg r, uint32_t s, uint32_t o, b_lean_obj_arg d) {
    (void)r; (void)s; (void)o; (void)d; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_region_read_bytes(b_lean_obj_arg r, uint32_t s, uint32_t o, uint32_t l) {
    (void)r; (void)s; (void)o; (void)l; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_region_zero_bytes(b_lean_obj_arg r, uint32_t s, uint32_t o, uint32_t l) {
    (void)r; (void)s; (void)o; (void)l; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_register_buffers(b_lean_obj_arg r, b_lean_obj_arg reg) {
    (void)r; (void)reg; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_unregister_buffers(b_lean_obj_arg r) { (void)r; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_register_files(b_lean_obj_arg r, b_lean_obj_arg a) { (void)r; (void)a; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_unregister_files(b_lean_obj_arg r) { (void)r; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_register_file_alloc_range(b_lean_obj_arg r, uint32_t o, uint32_t l) { (void)r; (void)o; (void)l; return linux_only_err(); }
LEAN_EXPORT uint32_t lean_uring_native_open_flags(uint32_t f) { return f; }
LEAN_EXPORT lean_obj_res lean_uring_buf_ring_create(b_lean_obj_arg r, uint32_t e, uint32_t s, uint16_t g) {
    (void)r; (void)e; (void)s; (void)g; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_buf_ring_read(b_lean_obj_arg b, uint16_t bid, uint32_t l) {
    (void)b; (void)bid; (void)l; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_buf_ring_recycle(b_lean_obj_arg b, uint16_t bid) {
    (void)b; (void)bid; return lean_box(0);
}
LEAN_EXPORT lean_obj_res lean_uring_buf_ring_destroy(b_lean_obj_arg r, b_lean_obj_arg b) {
    (void)r; (void)b; return linux_only_err();
}
LEAN_EXPORT lean_obj_res lean_uring_open_file(b_lean_obj_arg p, uint32_t f, uint32_t m) { (void)p; (void)f; (void)m; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_file_size(uint32_t fd) { (void)fd; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_ftruncate(uint32_t fd, uint64_t sz) { (void)fd; (void)sz; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_fallocate(uint32_t fd, uint64_t off, uint64_t len) { (void)fd; (void)off; (void)len; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_close_fd(uint32_t fd) { (void)fd; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_pipe(uint32_t u) { (void)u; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_tcp_listen(uint16_t p, uint32_t b) { (void)p; (void)b; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_tcp_listen_addr(b_lean_obj_arg h, uint16_t p, uint32_t b) { (void)h; (void)p; (void)b; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_tcp_socket(uint8_t v6) { (void)v6; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_encode_sockaddr(b_lean_obj_arg h, uint16_t p) { (void)h; (void)p; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_tcp_connect_loopback(uint16_t p) { (void)p; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_eventfd_create(uint32_t u) { (void)u; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_eventfd_signal(uint32_t fd) { (void)fd; return linux_only_err(); }
LEAN_EXPORT uint64_t lean_uring_current_tid(uint32_t u) { (void)u; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_set_tcp_nodelay(uint32_t fd, uint8_t en) { (void)fd; (void)en; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_ignore_sigpipe(uint32_t u) { (void)u; return linux_only_err(); }
LEAN_EXPORT lean_obj_res lean_uring_signalfd_term_int(uint32_t u) { (void)u; return linux_only_err(); }

#endif
