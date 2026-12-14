/*
 * Compile-time & runtime ABI verification against <linux/io_uring.h>.
 * Ensures Uring/ABI.lean and c/uring_shim.c match the Linux kernel ABI exactly.
 */
#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <netinet/in.h>
#include <linux/io_uring.h>
#include <linux/time_types.h>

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
_Static_assert(offsetof(struct io_uring_sqe, file_index)   == 44, "sqe.file_index offset");

/* CQE field offsets */
_Static_assert(offsetof(struct io_uring_cqe, user_data) == 0,  "cqe.user_data offset");
_Static_assert(offsetof(struct io_uring_cqe, res)       == 8,  "cqe.res offset");
_Static_assert(offsetof(struct io_uring_cqe, flags)     == 12, "cqe.flags offset");

/* Opcode numeric values matching Uring/ABI.lean */
_Static_assert(IORING_OP_NOP          == 0,  "IORING_OP_NOP");
_Static_assert(IORING_OP_FSYNC        == 3,  "IORING_OP_FSYNC");
_Static_assert(IORING_OP_READ_FIXED   == 4,  "IORING_OP_READ_FIXED");
_Static_assert(IORING_OP_WRITE_FIXED  == 5,  "IORING_OP_WRITE_FIXED");
_Static_assert(IORING_OP_TIMEOUT      == 11, "IORING_OP_TIMEOUT");
_Static_assert(IORING_OP_ACCEPT       == 13, "IORING_OP_ACCEPT");
_Static_assert(IORING_OP_ASYNC_CANCEL == 14, "IORING_OP_ASYNC_CANCEL");
_Static_assert(IORING_OP_LINK_TIMEOUT == 15, "IORING_OP_LINK_TIMEOUT");
_Static_assert(IORING_OP_CONNECT      == 16, "IORING_OP_CONNECT");
_Static_assert(IORING_OP_OPENAT       == 18, "IORING_OP_OPENAT");
_Static_assert(IORING_OP_CLOSE        == 19, "IORING_OP_CLOSE");
_Static_assert(IORING_OP_STATX        == 21, "IORING_OP_STATX");
_Static_assert(IORING_OP_READ         == 22, "IORING_OP_READ");
_Static_assert(IORING_OP_WRITE        == 23, "IORING_OP_WRITE");
_Static_assert(IORING_OP_SEND         == 26, "IORING_OP_SEND");
_Static_assert(IORING_OP_RECV         == 27, "IORING_OP_RECV");
_Static_assert(IORING_OP_SPLICE       == 30, "IORING_OP_SPLICE");
_Static_assert(IORING_OP_SHUTDOWN     == 34, "IORING_OP_SHUTDOWN");
_Static_assert(IORING_OP_RENAMEAT     == 35, "IORING_OP_RENAMEAT");
_Static_assert(IORING_OP_UNLINKAT     == 36, "IORING_OP_UNLINKAT");
_Static_assert(IORING_OP_MKDIRAT      == 37, "IORING_OP_MKDIRAT");
_Static_assert(IORING_OP_SEND_ZC      == 47, "IORING_OP_SEND_ZC");

/* SQE & CQE & setup flags matching Uring/ABI.lean */
_Static_assert(IOSQE_FIXED_FILE        == 0x1,       "IOSQE_FIXED_FILE");
_Static_assert(IOSQE_IO_LINK           == 0x4,       "IOSQE_IO_LINK");
_Static_assert(IOSQE_BUFFER_SELECT     == 0x20,      "IOSQE_BUFFER_SELECT");
_Static_assert(IORING_CQE_F_BUFFER     == 0x1,       "IORING_CQE_F_BUFFER");
_Static_assert(IORING_CQE_F_MORE       == 0x2,       "IORING_CQE_F_MORE");
_Static_assert(IORING_CQE_F_NOTIF      == 0x8,       "IORING_CQE_F_NOTIF");
_Static_assert(IORING_CQE_BUFFER_SHIFT == 16,        "IORING_CQE_BUFFER_SHIFT");
_Static_assert(IORING_ACCEPT_MULTISHOT == 0x1,       "IORING_ACCEPT_MULTISHOT");
_Static_assert(IORING_RECV_MULTISHOT   == 0x2,       "IORING_RECV_MULTISHOT");
_Static_assert(IORING_FSYNC_DATASYNC   == 0x1,       "IORING_FSYNC_DATASYNC");
_Static_assert(MSG_NOSIGNAL            == 0x4000,    "MSG_NOSIGNAL");
_Static_assert(SHUT_RD                 == 0,         "SHUT_RD");
_Static_assert(SHUT_WR                 == 1,         "SHUT_WR");
_Static_assert(SHUT_RDWR               == 2,         "SHUT_RDWR");
_Static_assert(IORING_FILE_INDEX_ALLOC == 0xFFFFFFFFU, "IORING_FILE_INDEX_ALLOC");
_Static_assert(STATX_SIZE              == 0x200U,    "STATX_SIZE");
_Static_assert(AT_REMOVEDIR            == 0x200,     "AT_REMOVEDIR");
_Static_assert(AT_EMPTY_PATH           == 0x1000,    "AT_EMPTY_PATH");
_Static_assert(sizeof(struct statx)    == 256,       "sizeof(struct statx)");
_Static_assert(offsetof(struct statx, stx_size) == 40, "statx.stx_size offset");
_Static_assert(sizeof(struct sockaddr_in)  == 16,    "sizeof(struct sockaddr_in)");
_Static_assert(sizeof(struct sockaddr_in6) == 28,    "sizeof(struct sockaddr_in6)");
_Static_assert(IORING_SETUP_SQPOLL        == (1U << 1),  "IORING_SETUP_SQPOLL");
_Static_assert(IORING_SETUP_SINGLE_ISSUER == (1U << 12), "IORING_SETUP_SINGLE_ISSUER");
_Static_assert(IORING_SETUP_DEFER_TASKRUN == (1U << 13), "IORING_SETUP_DEFER_TASKRUN");
_Static_assert(IORING_SETUP_NO_SQARRAY    == (1U << 16), "IORING_SETUP_NO_SQARRAY");
_Static_assert(IORING_FEAT_SINGLE_MMAP == (1U << 0), "IORING_FEAT_SINGLE_MMAP");
_Static_assert(IORING_FEAT_NODROP      == (1U << 1), "IORING_FEAT_NODROP");
_Static_assert(IORING_ENTER_GETEVENTS  == (1U << 0), "IORING_ENTER_GETEVENTS");
_Static_assert(IORING_ENTER_SQ_WAKEUP  == (1U << 1), "IORING_ENTER_SQ_WAKEUP");
_Static_assert(IORING_SQ_NEED_WAKEUP   == (1U << 0), "IORING_SQ_NEED_WAKEUP");
_Static_assert(IORING_SQ_CQ_OVERFLOW   == (1U << 1), "IORING_SQ_CQ_OVERFLOW");

/* Registration opcodes, timespec layout, and errno constants */
_Static_assert(IORING_REGISTER_BUFFERS     == 0,    "IORING_REGISTER_BUFFERS");
_Static_assert(IORING_UNREGISTER_BUFFERS   == 1,    "IORING_UNREGISTER_BUFFERS");
_Static_assert(IORING_REGISTER_FILES       == 2,    "IORING_REGISTER_FILES");
_Static_assert(IORING_UNREGISTER_FILES     == 3,    "IORING_UNREGISTER_FILES");
_Static_assert(IORING_REGISTER_PBUF_RING        == 22,   "IORING_REGISTER_PBUF_RING");
_Static_assert(IORING_UNREGISTER_PBUF_RING      == 23,   "IORING_UNREGISTER_PBUF_RING");
_Static_assert(IORING_REGISTER_FILE_ALLOC_RANGE == 25,   "IORING_REGISTER_FILE_ALLOC_RANGE");
_Static_assert(sizeof(struct io_uring_buf)      == 16,   "io_uring_buf must be 16 bytes");
_Static_assert(offsetof(struct io_uring_buf, addr) == 0, "io_uring_buf.addr offset");
_Static_assert(offsetof(struct io_uring_buf, len)  == 8, "io_uring_buf.len offset");
_Static_assert(offsetof(struct io_uring_buf, bid)  == 12,"io_uring_buf.bid offset");
_Static_assert(sizeof(struct io_uring_buf_ring) == 16,   "io_uring_buf_ring header size");
_Static_assert(offsetof(struct io_uring_buf_ring, tail) == 14, "io_uring_buf_ring.tail offset");
_Static_assert(sizeof(((struct io_uring_buf_ring *)0)->tail) == 2, "io_uring_buf_ring.tail is 16-bit");
_Static_assert(AT_FDCWD                    == -100, "AT_FDCWD");
_Static_assert(sizeof(struct __kernel_timespec) == 16, "__kernel_timespec size");
_Static_assert(offsetof(struct __kernel_timespec, tv_sec)  == 0, "tv_sec offset");
_Static_assert(offsetof(struct __kernel_timespec, tv_nsec) == 8, "tv_nsec offset");
_Static_assert(EPERM                       == 1,    "EPERM");
_Static_assert(ENOENT                      == 2,    "ENOENT");
_Static_assert(EINTR                       == 4,    "EINTR");
_Static_assert(EIO                         == 5,    "EIO");
_Static_assert(EBADF                       == 9,    "EBADF");
_Static_assert(EAGAIN                      == 11,   "EAGAIN");
_Static_assert(ENOMEM                      == 12,   "ENOMEM");
_Static_assert(EACCES                      == 13,   "EACCES");
_Static_assert(EFAULT                      == 14,   "EFAULT");
_Static_assert(EBUSY                       == 16,   "EBUSY");
_Static_assert(EEXIST                      == 17,   "EEXIST");
_Static_assert(EINVAL                      == 22,   "EINVAL");
_Static_assert(EMFILE                      == 24,   "EMFILE");
_Static_assert(EPIPE                       == 32,   "EPIPE");
_Static_assert(ETIME                       == 62,   "ETIME");
_Static_assert(ECONNRESET                  == 104,  "ECONNRESET");
_Static_assert(ENOBUFS                     == 105,  "ENOBUFS");
_Static_assert(ETIMEDOUT                   == 110,  "ETIMEDOUT");
_Static_assert(ECONNREFUSED                == 111,  "ECONNREFUSED");
_Static_assert(EALREADY                    == 114,  "EALREADY");
_Static_assert(EINPROGRESS                 == 115,  "EINPROGRESS");
_Static_assert(ECANCELED                   == 125,  "ECANCELED");

int main(void) {
    printf("abi_check: all io_uring ABI static assertions passed (sqe=%zuB, cqe=%zuB)\n",
           sizeof(struct io_uring_sqe), sizeof(struct io_uring_cqe));
    return 0;
}
