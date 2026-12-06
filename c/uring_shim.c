/*
 * Minimal Trusted Computing Base (TCB) C shim for lean-io-uring.
 *
 * Design principle:
 *   This file contains ZERO ring queue-management logic. It exposes only:
 *     1. Raw Linux syscalls: io_uring_setup, io_uring_enter, io_uring_register
 *     2. mmap / munmap lifecycle wrapped in a Lean external class
 *     3. C11 acquire/release atomic index loads & stores on shared ring memory
 *     4. Flat 64-byte SQE slot write and 16-byte CQE slot reads
 *
 * All SPSC ring state transitions, modular index arithmetic, ownership tracking,
 * and batching live in Lean 4 (Uring/Core.lean), parameterized over RingMem.
 */

#include <lean/lean.h>

#include <errno.h>
#include <stdatomic.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#ifdef __linux__

#include <linux/io_uring.h>
#include <sys/mman.h>
#include <sys/syscall.h>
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

typedef struct {
    int ring_fd;
    bool closed;

    /* mmap regions */
    void *sq_ring_ptr;
    size_t sq_ring_sz;
    void *cq_ring_ptr;   /* == sq_ring_ptr when single_mmap is true */
    size_t cq_ring_sz;
    bool single_mmap;

    struct io_uring_sqe *sqes;
    size_t sqes_sz;

    /* Shared atomic pointers into the mmap'd ring pages */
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

static void raw_ring_unmap_and_close(raw_ring_t *r) {
    if (!r || r->closed) return;
    r->closed = true;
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

static lean_external_class *get_raw_ring_class(void) {
    if (g_raw_ring_class == NULL) {
        g_raw_ring_class = lean_register_external_class(raw_ring_finalize, raw_ring_foreach);
    }
    return g_raw_ring_class;
}

static inline raw_ring_t *unbox_ring(b_lean_obj_arg obj) {
    return (raw_ring_t *)lean_get_external_data(obj);
}

/*
 * Setup a new io_uring instance.
 * Attempts IORING_SETUP_NO_SQARRAY first (Linux >= 6.6); falls back cleanly
 * to legacy identity sq_array initialization on older kernels.
 *
 * Lean signature:
 *   @[extern "lean_uring_setup"]
 *   opaque RawRing.setup (entries : UInt32) (flags : UInt32) : IO RawRing
 */
LEAN_EXPORT lean_obj_res lean_uring_setup(uint32_t entries, uint32_t flags) {
    struct io_uring_params p;
    memset(&p, 0, sizeof(p));

    bool want_no_sqarray = true;
    p.flags = flags | IORING_SETUP_NO_SQARRAY;
    int fd = sys_io_uring_setup(entries, &p);
    if (fd < 0 && errno == EINVAL) {
        /* Fallback for kernels < 6.6 that do not support NO_SQARRAY */
        want_no_sqarray = false;
        memset(&p, 0, sizeof(p));
        p.flags = flags;
        fd = sys_io_uring_setup(entries, &p);
    }
    if (fd < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_box(0)));
    }

    /* Require IORING_FEAT_NODROP so the kernel never silently drops CQEs */
    if (!(p.features & IORING_FEAT_NODROP)) {
        close(fd);
        return lean_io_result_mk_error(
            lean_mk_io_user_error(lean_mk_string("io_uring kernel lacks IORING_FEAT_NODROP")));
    }

    raw_ring_t *r = (raw_ring_t *)calloc(1, sizeof(raw_ring_t));
    if (!r) {
        close(fd);
        return lean_io_result_mk_error(lean_decode_io_error(ENOMEM, lean_box(0)));
    }
    r->ring_fd = fd;
    r->closed = false;
    r->features = p.features;
    r->no_sqarray = want_no_sqarray;

    size_t sq_sz = (size_t)p.sq_off.array + (size_t)p.sq_entries * sizeof(uint32_t);
    size_t cq_sz = (size_t)p.cq_off.cqes + (size_t)p.cq_entries * sizeof(struct io_uring_cqe);
    if (want_no_sqarray) {
        /* With NO_SQARRAY, sq_off.array is unused; ensure we map at least through flags/head/tail */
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
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_box(0)));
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
            return lean_io_result_mk_error(lean_decode_io_error(err, lean_box(0)));
        }
    }

    r->sqes_sz = (size_t)p.sq_entries * sizeof(struct io_uring_sqe);
    r->sqes = (struct io_uring_sqe *)mmap(NULL, r->sqes_sz, PROT_READ | PROT_WRITE,
                                          MAP_SHARED | MAP_POPULATE, fd, IORING_OFF_SQES);
    if (r->sqes == MAP_FAILED) {
        int err = errno;
        r->sqes = NULL;
        raw_ring_finalize(r);
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_box(0)));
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

    /* Legacy kernels without NO_SQARRAY: establish static identity mapping sq_array[i] = i */
    if (!want_no_sqarray) {
        uint32_t *sq_array = (uint32_t *)(sq_base + p.sq_off.array);
        for (uint32_t i = 0; i < r->sq_entries; i++) {
            sq_array[i] = i;
        }
    }

    lean_obj_res obj = lean_alloc_external(get_raw_ring_class(), r);
    return lean_io_result_mk_ok(obj);
}

/* Explicit close (idempotent; finalizer also closes if forgotten) */
LEAN_EXPORT lean_obj_res lean_uring_close(b_lean_obj_arg ring_obj) {
    raw_ring_unmap_and_close(unbox_ring(ring_obj));
    return lean_box(0);
}

/* Ring geometry & metadata accessors (BaseIO UInt32 / Bool) */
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

/*
 * Atomic SPSC synchronization primitives (C11 acquire/release).
 * Notice these are BaseIO primitives with zero heap allocation.
 */
LEAN_EXPORT uint32_t lean_uring_sq_load_head_acquire(b_lean_obj_arg ring_obj) {
    return atomic_load_explicit(unbox_ring(ring_obj)->sq_head, memory_order_acquire);
}

LEAN_EXPORT lean_obj_res lean_uring_sq_store_tail_release(b_lean_obj_arg ring_obj, uint32_t val) {
    atomic_store_explicit(unbox_ring(ring_obj)->sq_tail, val, memory_order_release);
    return lean_box(0);
}

LEAN_EXPORT uint32_t lean_uring_sq_load_flags_acquire(b_lean_obj_arg ring_obj) {
    return atomic_load_explicit(unbox_ring(ring_obj)->sq_flags, memory_order_acquire);
}

LEAN_EXPORT uint32_t lean_uring_cq_load_tail_acquire(b_lean_obj_arg ring_obj) {
    return atomic_load_explicit(unbox_ring(ring_obj)->cq_tail, memory_order_acquire);
}

LEAN_EXPORT lean_obj_res lean_uring_cq_store_head_release(b_lean_obj_arg ring_obj, uint32_t val) {
    atomic_store_explicit(unbox_ring(ring_obj)->cq_head, val, memory_order_release);
    return lean_box(0);
}

/*
 * Non-atomic 64-byte SQE slot write (caller must hold ownership via RingMem protocol).
 */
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
    uint16_t buf_index
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    struct io_uring_sqe *sqe = &r->sqes[slot_idx & r->sq_mask];
    memset(sqe, 0, sizeof(*sqe));
    sqe->opcode    = opcode;
    sqe->flags     = flags;
    sqe->ioprio    = ioprio;
    sqe->fd        = (int32_t)fd_bits;
    sqe->off       = off;
    sqe->addr      = addr;
    sqe->len       = len;
    sqe->rw_flags  = op_flags;
    sqe->user_data = user_data;
    sqe->buf_index = buf_index;
    return lean_box(0);
}

/*
 * Non-atomic 16-byte CQE field readers (zero-allocation BaseIO primitives).
 */
LEAN_EXPORT uint64_t lean_uring_cqe_user_data(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    return r->cqes[slot_idx & r->cq_mask].user_data;
}

LEAN_EXPORT uint32_t lean_uring_cqe_res_bits(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    return (uint32_t)r->cqes[slot_idx & r->cq_mask].res;
}

LEAN_EXPORT uint32_t lean_uring_cqe_flags(b_lean_obj_arg ring_obj, uint32_t slot_idx) {
    raw_ring_t *r = unbox_ring(ring_obj);
    return r->cqes[slot_idx & r->cq_mask].flags;
}

/*
 * io_uring_enter syscall wrapper.
 * Returns positive/zero submitted count as UInt32 in IO, or IO.Error on failure.
 */
LEAN_EXPORT lean_obj_res lean_uring_enter(
    b_lean_obj_arg ring_obj,
    uint32_t to_submit,
    uint32_t min_complete,
    uint32_t flags
) {
    raw_ring_t *r = unbox_ring(ring_obj);
    if (r->closed) {
        return lean_io_result_mk_error(lean_decode_io_error(EBADF, lean_box(0)));
    }
    int ret = sys_io_uring_enter(r->ring_fd, to_submit, min_complete, flags);
    if (ret < 0) {
        int err = errno;
        return lean_io_result_mk_error(lean_decode_io_error(err, lean_box(0)));
    }
    return lean_io_result_mk_ok(lean_box_uint32((uint32_t)ret));
}

#else /* Non-Linux stub (allows Lean library & proofs to compile and link on macOS) */

LEAN_EXPORT lean_obj_res lean_uring_setup(uint32_t entries, uint32_t flags) {
    (void)entries; (void)flags;
    return lean_io_result_mk_error(
        lean_mk_io_user_error(lean_mk_string("io_uring is only supported on Linux")));
}
LEAN_EXPORT lean_obj_res lean_uring_close(b_lean_obj_arg r) { (void)r; return lean_box(0); }
LEAN_EXPORT uint32_t lean_uring_sq_entries(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_cq_entries(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_features(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint8_t lean_uring_no_sqarray(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_sq_load_head_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_sq_store_tail_release(b_lean_obj_arg r, uint32_t v) { (void)r; (void)v; return lean_box(0); }
LEAN_EXPORT uint32_t lean_uring_sq_load_flags_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT uint32_t lean_uring_cq_load_tail_acquire(b_lean_obj_arg r) { (void)r; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_cq_store_head_release(b_lean_obj_arg r, uint32_t v) { (void)r; (void)v; return lean_box(0); }
LEAN_EXPORT lean_obj_res lean_uring_write_sqe(
    b_lean_obj_arg r, uint32_t s, uint8_t op, uint8_t fl, uint16_t ip,
    uint32_t fd, uint64_t off, uint64_t addr, uint32_t len, uint32_t ofl,
    uint64_t ud, uint16_t bi) {
    (void)r; (void)s; (void)op; (void)fl; (void)ip; (void)fd;
    (void)off; (void)addr; (void)len; (void)ofl; (void)ud; (void)bi;
    return lean_box(0);
}
LEAN_EXPORT uint64_t lean_uring_cqe_user_data(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT uint32_t lean_uring_cqe_res_bits(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT uint32_t lean_uring_cqe_flags(b_lean_obj_arg r, uint32_t s) { (void)r; (void)s; return 0; }
LEAN_EXPORT lean_obj_res lean_uring_enter(b_lean_obj_arg r, uint32_t a, uint32_t b, uint32_t c) {
    (void)r; (void)a; (void)b; (void)c;
    return lean_io_result_mk_error(
        lean_mk_io_user_error(lean_mk_string("io_uring is only supported on Linux")));
}

#endif
