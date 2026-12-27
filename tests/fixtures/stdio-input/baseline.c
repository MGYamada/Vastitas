/* Independent C comparison on the benchmark's ASCII decimal input.
   The timed operation owns a vector and observes its ends and the next
   token. It does not have to implement arbitrary precision or Unicode. */
#include <errno.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static unsigned char buffer[65536];
static size_t cursor, available;

static int take(void) {
    if (cursor == available) {
        ssize_t n;
        do n = read(0, buffer, sizeof buffer); while (n < 0 && errno == EINTR);
        if (n <= 0) return -1;
        cursor = 0;
        available = (size_t)n;
    }
    return buffer[cursor++];
}

static int white(int c) { return c == ' ' || (c >= 9 && c <= 13); }

static int start(void) {
    int c;
    do c = take(); while (white(c));
    return c;
}

static int decimal(int64_t *out) {
    int c = start();
    int neg = c == '-';
    if (neg) c = take();
    if (c < '0' || c > '9') return 0;
    uint64_t x = 0, limit = (uint64_t)INT64_MAX + neg;
    do {
        unsigned d = (unsigned)(c - '0');
        if (x > (limit - d) / 10) return 0;
        x = 10 * x + d;
        c = take();
    } while (c >= '0' && c <= '9');
    if (!white(c)) return 0;
    *out = x > INT64_MAX ? INT64_MIN : neg ? -(int64_t)x : (int64_t)x;
    return 1;
}

int main(void) {
    int64_t count;
    if (!decimal(&count) || count < 0 || (uint64_t)count > SIZE_MAX / sizeof(int64_t)) return 1;
    size_t n = (size_t)count;
    int64_t *xs = malloc(n * sizeof(*xs));
    if (n && !xs) return 1;
    int status = 1;
    for (size_t i = 0; i < n; ++i)
        if (!decimal(xs + i)) goto done;
    char tail[8];
    size_t k = 0;
    for (int c = start(); !white(c); c = take()) {
        if (c < 0 || k >= sizeof(tail) - 1) goto done;
        tail[k++] = (char)c;
    }
    tail[k] = 0;
    if (strcmp(tail, "END")) goto done;
    if (printf("%zu %" PRId64 " %" PRId64 " %s\n",
               n, n ? xs[0] : 0, n ? xs[n-1] : 0, tail) >= 0 && !fflush(stdout))
        status = 0;
done:
    free(xs);
    return status;
}
