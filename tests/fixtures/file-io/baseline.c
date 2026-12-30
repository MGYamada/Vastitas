/* Same POSIX half-open byte ranges, EINTR handling and close policy as
   the Vastitas examples. Compile with WHOLE=1 or WHOLE=0. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#ifdef COUNTERS
void *count_malloc(size_t);
void count_copy(void *, const void *, size_t, _Bool);
#define alloc_bytes(n) count_malloc(n)
#define copy_bytes(to, src, n) count_copy(to, src, n, 0)
#else
#define alloc_bytes(n) malloc(n)
#define copy_bytes(to, src, n) memcpy(to, src, n)
#endif

#ifdef MEASURE
void measure_begin(void);
void measure_end(void);
#else
#define measure_begin() ((void)0)
#define measure_end() ((void)0)
#endif

#if IDLE
int main(void) { return 0; }
#else
static int start(const char *path, int flags) {
    int fd;
    do fd = open(path, flags | O_CLOEXEC, 0666); while (fd < 0 && errno == EINTR);
    if (fd < 0) exit(1);
    return fd;
}

static size_t read_some(int fd, unsigned char *p, size_t n) {
    ssize_t k;
    do k = read(fd, p, n); while (k < 0 && errno == EINTR);
    if (k < 0) exit(1);
    return (size_t)k;
}

static void write_all(int fd, const unsigned char *p, size_t n) {
    while (n) {
        ssize_t k = write(fd, p, n);
        if (k < 0 && errno == EINTR) continue;
        if (k <= 0) exit(1);
        p += k;
        n -= (size_t)k;
    }
}

int main(void) {
#if WHOLE
    measure_begin();
#endif
    int in = start("input", O_RDONLY);
    size_t capacity = WHOLE ? 8192 : 65536;
#if WHOLE
    struct stat info;
    if (!fstat(in, &info) && S_ISREG(info.st_mode) &&
        info.st_size > 0 && info.st_size <= 134217728)
        capacity = (size_t)info.st_size + 1;
#endif
    unsigned char *buffer = alloc_bytes(capacity);
    if (!buffer) return 1;
#if WHOLE
    size_t used = 0;
    for (;;) {
        if (used == capacity) {
            if (capacity > SIZE_MAX / 2) return 1;
            capacity *= 2;
            unsigned char *next = alloc_bytes(capacity);
            if (!next) return 1;
            copy_bytes(next, buffer, used);
            free(buffer);
            buffer = next;
        }
        size_t n = read_some(in, buffer + used, capacity - used);
        if (!n) break;
        used += n;
    }
    close(in);
    int out = start("output", O_WRONLY | O_CREAT | O_TRUNC);
    write_all(out, buffer, used);
    close(out);
    measure_end();
#else
    int out = start("output", O_WRONLY | O_CREAT | O_TRUNC);
    measure_begin();
    size_t n;
    while ((n = read_some(in, buffer, capacity))) write_all(out, buffer, n);
    measure_end();
    close(in);
    close(out);
#endif
    free(buffer);
    return 0;
}
#endif
