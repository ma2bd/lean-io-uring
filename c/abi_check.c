/*
 * Compile-time & runtime ABI verification against <linux/io_uring.h>.
 * Ensures Uring/ABI.lean and c/uring_shim.c match the Linux kernel ABI exactly.
 */
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <linux/io_uring.h>

/* Struct sizes */
_Static_assert(sizeof(struct io_uring_sqe) == 64, "io_uring_sqe must be 64 bytes");
_Static_assert(sizeof(struct io_uring_cqe) == 16, "io_uring_cqe must be 16 bytes");

/* SQE field offsets */
_Static_assert(offsetof(struct io_uring_sqe, opcode)       == 0,  "sqe.opcode offset");
_Static_assert(offsetof(struct io_uring_sqe, flags)        == 1,  "sqe.flags offset");
_Static_assert(offsetof(struct io_uring_sqe, ioprio)       == 2,  "sqe.ioprio offset");
_Static_assert(offsetof(struct io_uring_sqe, fd)           == 4,  "sqe.fd offset");
_Static_assert(offsetof(struct io_uring_sqe, off)          == 8,  "sqe.off offset");
_Static_assert(offsetof(struct io_uring_sqe, addr)         == 16, "sqe.addr offset");
_Static_assert(offsetof(struct io_uring_sqe, len)          == 24, "sqe.len offset");
_Static_assert(offsetof(struct io_uring_sqe, rw_flags)     == 28, "sqe.op_flags offset");
_Static_assert(offsetof(struct io_uring_sqe, user_data)    == 32, "sqe.user_data offset");
_Static_assert(offsetof(struct io_uring_sqe, buf_index)    == 40, "sqe.buf_index offset");
_Static_assert(offsetof(struct io_uring_sqe, personality)  == 42, "sqe.personality offset");
_Static_assert(offsetof(struct io_uring_sqe, splice_fd_in) == 44, "sqe.splice_fd_in offset");

/* CQE field offsets */
_Static_assert(offsetof(struct io_uring_cqe, user_data) == 0,  "cqe.user_data offset");
_Static_assert(offsetof(struct io_uring_cqe, res)       == 8,  "cqe.res offset");
_Static_assert(offsetof(struct io_uring_cqe, flags)     == 12, "cqe.flags offset");

/* Opcode numeric values matching Uring/ABI.lean */
_Static_assert(IORING_OP_NOP          == 0,  "IORING_OP_NOP");
_Static_assert(IORING_OP_READ_FIXED   == 4,  "IORING_OP_READ_FIXED");
_Static_assert(IORING_OP_WRITE_FIXED  == 5,  "IORING_OP_WRITE_FIXED");
_Static_assert(IORING_OP_ACCEPT       == 13, "IORING_OP_ACCEPT");
_Static_assert(IORING_OP_ASYNC_CANCEL == 14, "IORING_OP_ASYNC_CANCEL");
_Static_assert(IORING_OP_CLOSE        == 19, "IORING_OP_CLOSE");
_Static_assert(IORING_OP_READ         == 22, "IORING_OP_READ");
_Static_assert(IORING_OP_WRITE        == 23, "IORING_OP_WRITE");
_Static_assert(IORING_OP_SEND         == 26, "IORING_OP_SEND");
_Static_assert(IORING_OP_RECV         == 27, "IORING_OP_RECV");

/* Feature / setup / enter / SQ flags matching Uring/ABI.lean */
_Static_assert(IORING_SETUP_NO_SQARRAY == (1U << 16), "IORING_SETUP_NO_SQARRAY");
_Static_assert(IORING_FEAT_SINGLE_MMAP == (1U << 0),  "IORING_FEAT_SINGLE_MMAP");
_Static_assert(IORING_FEAT_NODROP      == (1U << 1),  "IORING_FEAT_NODROP");
_Static_assert(IORING_ENTER_GETEVENTS  == (1U << 0),  "IORING_ENTER_GETEVENTS");
_Static_assert(IORING_SQ_CQ_OVERFLOW   == (1U << 1),  "IORING_SQ_CQ_OVERFLOW");

/* Registration opcodes and standard Linux errno values used in Uring/ABI.lean */
_Static_assert(IORING_REGISTER_BUFFERS   == 0,   "IORING_REGISTER_BUFFERS");
_Static_assert(IORING_UNREGISTER_BUFFERS == 1,   "IORING_UNREGISTER_BUFFERS");
_Static_assert(EINTR                     == 4,   "EINTR");
_Static_assert(EAGAIN                    == 11,  "EAGAIN");
_Static_assert(ECANCELED                 == 125, "ECANCELED");

int main(void) {
    printf("abi_check: all io_uring ABI static assertions passed (sqe=%zuB, cqe=%zuB)\n",
           sizeof(struct io_uring_sqe), sizeof(struct io_uring_cqe));
    return 0;
}
