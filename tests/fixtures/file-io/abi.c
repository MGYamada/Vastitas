/* Check the file ABI used by FileHandle, FileRead and FileSeek. */
#define _GNU_SOURCE
#include <sys/stat.h>
#include <stddef.h>
#include <fcntl.h>
#include <unistd.h>
#include <errno.h>

#define VERIFY(x) _Static_assert(x, #x)
VERIFY(sizeof(struct stat) == 144 && _Alignof(struct stat) <= 16);
VERIFY(sizeof(off_t) == 8 && sizeof(ssize_t) == 8 && sizeof(int) == 4);
VERIFY(S_IFMT == 0xf000 && S_IFREG == 0x8000);
VERIFY(SEEK_SET == 0 && SEEK_CUR == 1 && SEEK_END == 2);
VERIFY(O_RDONLY == 0 && O_WRONLY == 1 && O_RDWR == 2);
VERIFY(EINTR == 4 && EINVAL == 22 && ENOENT == 2);
#ifdef __APPLE__
VERIFY(offsetof(struct stat, st_mode) == 4 && offsetof(struct stat, st_size) == 96);
VERIFY(O_CREAT == 512 && O_TRUNC == 1024 && O_APPEND == 8);
VERIFY(O_EXCL == 2048 && O_CLOEXEC == 0x1000000);
#else
VERIFY(offsetof(struct stat, st_mode) == 24 && offsetof(struct stat, st_size) == 48);
VERIFY(O_CREAT == 64 && O_TRUNC == 512 && O_APPEND == 1024);
VERIFY(O_EXCL == 128 && O_CLOEXEC == 0x80000);
#endif
