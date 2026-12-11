/* Count the heap allocations of one process (#753).
 *
 * Preloaded into a timed program (LD_PRELOAD on Linux, DYLD_INSERT_LIBRARIES
 * on macOS), this library observes every malloc, calloc, realloc, aligned
 * allocation and free that reaches the C library, from the program, the
 * storage runtime or the C library itself. At exit it writes one JSON object
 * to the file named by VASTITAS_ALLOCATION_REPORT:
 *
 *   allocations      allocation calls that returned memory
 *   frees            free calls of a non-null pointer
 *   allocated_bytes  usable bytes of all allocations
 *   peak_live_bytes  the most usable bytes live at one time
 *   retained_bytes   usable bytes still live when the library is finalized
 *
 * Sizes are usable sizes as the allocator reports them, so they are
 * comparable between runs on one host, not between hosts. The counter adds
 * no allocation of its own. It is a measurement aid, not part of a program. */
#if defined(__linux__)
#define _GNU_SOURCE
#endif
#include <errno.h>
#include <fcntl.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

static atomic_uint_least64_t allocations, frees, allocated, live, peak;

static void note_allocation(size_t usable) {
    atomic_fetch_add_explicit(&allocations, 1, memory_order_relaxed);
    atomic_fetch_add_explicit(&allocated, usable, memory_order_relaxed);
    uint_least64_t now = atomic_fetch_add_explicit(&live, usable, memory_order_relaxed) + usable;
    uint_least64_t high = atomic_load_explicit(&peak, memory_order_relaxed);
    while (now > high && !atomic_compare_exchange_weak_explicit(&peak, &high, now, memory_order_relaxed,
                                                                memory_order_relaxed)) {
    }
}

static void note_free(size_t usable) {
    atomic_fetch_add_explicit(&frees, 1, memory_order_relaxed);
    atomic_fetch_sub_explicit(&live, usable, memory_order_relaxed);
}

static char *decimal(char *at, uint_least64_t value) {
    char digits[24];
    int count = 0;
    do digits[count++] = (char)('0' + value % 10); while ((value /= 10) != 0);
    while (count) *at++ = digits[--count];
    return at;
}

static char *field(char *at, const char *name, uint_least64_t value, int last) {
    *at++ = '"';
    size_t length = strlen(name);
    memcpy(at, name, length);
    at += length;
    *at++ = '"';
    *at++ = ':';
    *at++ = ' ';
    at = decimal(at, value);
    if (!last) {
        *at++ = ',';
        *at++ = ' ';
    }
    return at;
}

__attribute__((destructor)) static void report(void) {
    const char *path = getenv("VASTITAS_ALLOCATION_REPORT");
    if (!path) return;
    char text[256], *at = text;
    *at++ = '{';
    at = field(at, "allocations", atomic_load(&allocations), 0);
    at = field(at, "frees", atomic_load(&frees), 0);
    at = field(at, "allocated_bytes", atomic_load(&allocated), 0);
    at = field(at, "peak_live_bytes", atomic_load(&peak), 0);
    at = field(at, "retained_bytes", atomic_load(&live), 1);
    *at++ = '}';
    *at++ = '\n';
    int fd = open(path, O_WRONLY | O_CREAT | O_TRUNC, 0644);
    if (fd < 0) return;
    for (const char *next = text; next < at;) {
        ssize_t written = write(fd, next, (size_t)(at - next));
        if (written <= 0) break;
        next += written;
    }
    close(fd);
}

#if defined(__APPLE__)
#include <malloc/malloc.h>

/* dyld rebinds every other image's calls of the originals to these functions;
 * the calls below, inside this image, still reach the originals. */
#define INTERPOSE(replacement, original)                                                           \
    __attribute__((used)) static const struct {                                                    \
        const void *replacement_function;                                                          \
        const void *original_function;                                                             \
    } interpose_##original __attribute__((section("__DATA,__interpose"))) = {                      \
        (const void *)(uintptr_t)&replacement, (const void *)(uintptr_t)&original}

static void *count_malloc(size_t size) {
    void *p = malloc(size);
    if (p) note_allocation(malloc_size(p));
    return p;
}

static void *count_calloc(size_t count, size_t size) {
    void *p = calloc(count, size);
    if (p) note_allocation(malloc_size(p));
    return p;
}

static void *count_valloc(size_t size) {
    void *p = valloc(size);
    if (p) note_allocation(malloc_size(p));
    return p;
}

static void *count_aligned_alloc(size_t alignment, size_t size) {
    void *p = aligned_alloc(alignment, size);
    if (p) note_allocation(malloc_size(p));
    return p;
}

static int count_posix_memalign(void **out, size_t alignment, size_t size) {
    int status = posix_memalign(out, alignment, size);
    if (status == 0 && *out) note_allocation(malloc_size(*out));
    return status;
}

static void *count_realloc(void *old, size_t size) {
    size_t before = old ? malloc_size(old) : 0;
    void *p = realloc(old, size);
    if (p || size == 0) {
        if (old) note_free(before);
        if (p) note_allocation(malloc_size(p));
    }
    return p;
}

static void *count_reallocf(void *old, size_t size) {
    size_t before = old ? malloc_size(old) : 0;
    void *p = reallocf(old, size);
    /* reallocf frees the old block even when it fails. */
    if (old) note_free(before);
    if (p) note_allocation(malloc_size(p));
    return p;
}

static void count_free(void *p) {
    if (p) note_free(malloc_size(p));
    free(p);
}

INTERPOSE(count_malloc, malloc);
INTERPOSE(count_calloc, calloc);
INTERPOSE(count_valloc, valloc);
INTERPOSE(count_aligned_alloc, aligned_alloc);
INTERPOSE(count_posix_memalign, posix_memalign);
INTERPOSE(count_realloc, realloc);
INTERPOSE(count_reallocf, reallocf);
INTERPOSE(count_free, free);

#elif defined(__GLIBC__)
#include <malloc.h>

/* glibc exports its allocator under these names, so the replacements below
 * reach it without dlsym, which may itself allocate. */
extern void *__libc_malloc(size_t);
extern void *__libc_calloc(size_t, size_t);
extern void *__libc_realloc(void *, size_t);
extern void *__libc_memalign(size_t, size_t);
extern void __libc_free(void *);

void *malloc(size_t size) {
    void *p = __libc_malloc(size);
    if (p) note_allocation(malloc_usable_size(p));
    return p;
}

void *calloc(size_t count, size_t size) {
    void *p = __libc_calloc(count, size);
    if (p) note_allocation(malloc_usable_size(p));
    return p;
}

void *realloc(void *old, size_t size) {
    size_t before = old ? malloc_usable_size(old) : 0;
    void *p = __libc_realloc(old, size);
    if (p || size == 0) {
        if (old) note_free(before);
        if (p) note_allocation(malloc_usable_size(p));
    }
    return p;
}

void *memalign(size_t alignment, size_t size) {
    void *p = __libc_memalign(alignment, size);
    if (p) note_allocation(malloc_usable_size(p));
    return p;
}

void *aligned_alloc(size_t alignment, size_t size) { return memalign(alignment, size); }

void *valloc(size_t size) { return memalign((size_t)sysconf(_SC_PAGESIZE), size); }

void *pvalloc(size_t size) {
    size_t page = (size_t)sysconf(_SC_PAGESIZE);
    if (size > SIZE_MAX - page) {
        errno = ENOMEM;
        return NULL;
    }
    return memalign(page, (size + page - 1) / page * page);
}

void *reallocarray(void *old, size_t count, size_t size) {
    if (size && count > SIZE_MAX / size) {
        errno = ENOMEM;
        return NULL;
    }
    return realloc(old, count * size);
}

int posix_memalign(void **out, size_t alignment, size_t size) {
    if (alignment % sizeof(void *) || (alignment & (alignment - 1))) return EINVAL;
    void *p = memalign(alignment, size);
    if (!p) return ENOMEM;
    *out = p;
    return 0;
}

void free(void *p) {
    if (p) note_free(malloc_usable_size(p));
    __libc_free(p);
}

#else
#error "the allocation counter supports macOS and glibc"
#endif
