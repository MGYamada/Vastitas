/* Replace only the four POSIX calls of the compiled file-IO runtime.
   Every logical path denotes a distinct reusable descriptor. */
#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <fcntl.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define CHECK(expr) do { if (!(expr)) { fprintf(stderr, "file fault fixture line %d\n", __LINE__); _Exit(90); } } while (0)

enum channel {
    INPUT, OUTPUT, EARLY, ZERO, RECOVER, PROPAGATE, RETRY, PARTIAL,
    COPYSRC, COPYDST, LOOP, READFAIL, READTEXT,
    BROKEN_SRC, SINK, SOURCE, BROKEN_DST, FLUSH_SRC, FLUSH_DST, CAUSE, CONVERT, COUNT
};
static const char *paths[] = {
    "input", "output", "early", "zero", "recover", "propagate", "retry",
    "partial", "copysrc", "copydst", "loop", "readfail", "readtext",
    "broken_src", "sink", "source", "broken_dst", "flush_src", "flush_dst", "cause", "convert"
};
struct channel_state {
    int live, opened, closed, attempts, failed;
    size_t offset;
};
static struct channel_state channels[COUNT];
static int missing, attempts;
static const unsigned char contents[] = {65, 0, 255, 66};

static int active(int fd) {
    int which = fd - 100;
    CHECK(which >= 0 && which < COUNT && channels[which].live);
    return which;
}

int fixture_open(const char *path, int flags, ...) {
    CHECK(flags & O_CLOEXEC);
    if (!strcmp(path, "missing")) {
        CHECK(channels[EARLY].live);
        missing++;
        errno = ENOENT;
        return -1;
    }
    for (int i = 0; i < COUNT; i++) {
        if (strcmp(paths[i], path)) continue;
        if (i == INPUT && ++attempts == 1) {
            errno = EINTR;
            return -1;
        }
        struct channel_state *s = &channels[i];
        CHECK(!s->live);
        s->live = 1;
        s->opened++;
        return 100 + i;
    }
    CHECK(0);
}

int fixture_close(int fd) {
    int which = active(fd);
    struct channel_state *s = &channels[which];
    if (which == OUTPUT || which == RECOVER || which == RETRY || which == COPYDST)
        CHECK(s->offset == sizeof contents);
    if (which == PARTIAL || which == SINK || which == BROKEN_DST) CHECK(s->offset == 1);
    if (which == FLUSH_DST) CHECK(s->failed && s->offset == sizeof contents);
    if (which == ZERO) CHECK(!s->offset);
    s->live = 0;
    s->closed++;
    if (which == EARLY) {
        errno = EINTR;  /* the descriptor has already been released */
        return -1;
    }
    return 0;
}

ssize_t fixture_read(int fd, void *to, size_t n) {
    int which = active(fd);
    struct channel_state *s = &channels[which];
    CHECK(which == INPUT || which == COPYSRC || which == READFAIL || which == READTEXT ||
          which == BROKEN_SRC || which == SOURCE || which == FLUSH_SRC);
    if (!n) return 0;
    if (++s->attempts % 2) {
        errno = EINTR;
        return -1;
    }
    if ((which == READFAIL || which == READTEXT || which == BROKEN_SRC) && s->offset == 1) {
        errno = EIO;
        return -1;
    }
    if (s->offset == sizeof contents) return 0;
    *(unsigned char *)to = contents[s->offset++];
    return 1;
}

ssize_t fixture_write(int fd, const void *from, size_t n) {
    if (fd < 3) return write(fd, from, n);
    int which = active(fd);
    struct channel_state *s = &channels[which];
    if (!n || which == ZERO) return 0;
    if (++s->attempts % 2) {
        errno = EINTR;
        return -1;
    }
    if ((which == RECOVER || which == PROPAGATE || which == RETRY || which == PARTIAL ||
         which == BROKEN_DST || which == FLUSH_DST || which == CAUSE || which == CONVERT)
        && s->offset == 1 && !s->failed++) {
        errno = EIO;
        return -1;
    }
    CHECK(s->offset < sizeof contents && *(const unsigned char *)from == contents[s->offset]);
    ++s->offset;
    return 1;
}

__attribute__((destructor)) static void verify(void) {
    CHECK(missing == 1 && attempts == 2);
    for (int i = 0; i < COUNT; i++) {
        CHECK(!channels[i].live);
        CHECK(channels[i].opened == channels[i].closed);
        CHECK(channels[i].opened == (i == LOOP ? 768 : 1));
    }
    CHECK(channels[CAUSE].failed && channels[CONVERT].failed);
    CHECK(channels[RECOVER].failed && channels[RETRY].failed && channels[PROPAGATE].failed);
}
