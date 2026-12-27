#ifndef VASTITAS_RUNTIME_STREAMS_H
#define VASTITAS_RUNTIME_STREAMS_H

/* One host buffer per executable. Either the indexed output shim or the
   fallible IO shim owns it. Both obey the same ordering and exit rules. */
/* leanc's freestanding include tree does not supply the POSIX headers. */
extern ptrdiff_t write(int, const void *, size_t);
extern int isatty(int);
extern void *malloc(size_t);
extern void free(void *);
extern LEAN_NORETURN void _Exit(int);
typedef void (*handler)(int);
extern handler signal(int, handler);
#ifdef __APPLE__
extern int *__error(void);
#define OS_ERROR (*__error())
#else
extern int *__errno_location(void);
#define OS_ERROR (*__errno_location())
#endif
enum { INTERRUPTED = 4, BROKEN_PIPE = 13 };

static char pending[65536];
static size_t used;
static int deferred;
static int terminal = -1;

static int write_bytes(int fd, const char *p, size_t size) {
    while (size) {
        ptrdiff_t sent = write(fd, p, size);
        if (sent > 0) { p += sent; size -= (size_t)sent; }
        else if (!sent || OS_ERROR != INTERRUPTED) return sent ? OS_ERROR : 5;
    }
    return 0;
}

static int drain(void) {
    if (deferred) {
        int previous = deferred;
        deferred = 0;
        return previous;
    }
    size_t n = used;
    used = 0;
    return write_bytes(1, pending, n);
}

static void start_output(void) {
    /* Receive EPIPE as a write error on both supported POSIX hosts. */
    (void)signal(BROKEN_PIPE, (handler)1);
    terminal = isatty(1) == 1;
}

static int buffer_output(const char *p, size_t n) {
    if (deferred || n > sizeof pending - used) {
        int code = drain();
        if (code) return code;
    }
    if (n > sizeof pending) return write_bytes(1, p, n);
    __builtin_memcpy(pending + used, p, n);
    used += n;
    return 0;
}

/* Keep a failed ordering flush on stdout. It cannot turn a successful
   stderr write into a failure. A later stdout operation consumes it. */
static void before_stderr(void) {
    if (!deferred) deferred = drain();
}

static uint32_t finish_output(uint32_t status) {
    return drain() && !status ? 1 : status;
}

#endif
