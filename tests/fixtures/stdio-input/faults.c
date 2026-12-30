/* Deterministic short transfers. Use the same buffer and decoder as a
   linked executable, substituting only the two host transfer functions. */
#include "host.h"
extern LEAN_NORETURN void _Exit(int);
#ifdef __APPLE__
extern int *__error(void);
#define OS_ERROR (*__error())
#else
extern int *__errno_location(void);
#define OS_ERROR (*__errno_location())
#endif
enum { INTEGER = 0, INVALID_UTF8 = 1, READ_FAULT = 4, WRITE_FAULT = 5, INTERRUPTED = 4 };
int fixture_isatty(int fd) { (void)fd; return 0; }

extern void vastitas_initialize_v1(void);
#define CHECK(x) do { if (!(x)) _Exit(__LINE__); } while (0)

static const unsigned char *source;
static size_t requests;
static int fail_after_prefix;

ptrdiff_t fixture_read(int fd, void *out, size_t n) {
    CHECK(fd == 0 && n > 0);
    if (++requests % 2 == 1) {
        OS_ERROR = INTERRUPTED;
        return -1;
    }
    if (*source) {
        *(unsigned char *)out = *source++;
        return 1;
    }
    if (!fail_after_prefix) return 0;
    OS_ERROR = 5;
    return -1;
}

static char written[64];
static size_t sent, attempts;
static int fail_output;

ptrdiff_t fixture_write(int fd, const void *in, size_t n) {
    CHECK((fd == 1 || fd == 2) && n > 0 && sent < sizeof written);
    if (++attempts % 2 == 1) {
        OS_ERROR = INTERRUPTED;
        return -1;
    }
    if (fd == 1 && fail_output && sent == 1) {
        OS_ERROR = 32;
        return -1;
    }
    written[sent++] = *(const char *)in;
    return 1;
}

static void failure(Value result, unsigned tag, size_t payload) {
    CHECK(lean_obj_tag(result) == 1);
    Value detail = vastitas_io_peek_v1(result);
    CHECK(!lean_is_scalar(detail) && lean_obj_tag(detail) == tag);
    CHECK(lean_unbox(vastitas_io_peek_v1(detail)) == payload);
    lean_dec(result);
}

static void sticky(char which) {
    fail_after_prefix = 1;
    source = (const unsigned char *)(which == 'b' ? "1 -2 12" : which == 'd' ? "\xffxyz" : "A\xe3\x81");
    Value dst = lean_alloc_ctor(0, 1, 0);
    lean_ctor_set(dst, 0, lean_mk_string("saved"));
    if (which == 'b') {
        failure(vastitas_io_read_vec_v1(1, lean_box(3)), READ_FAULT, 5);
    } else {
        if (which == 'd') failure(vastitas_io_token_v1(1, dst), INVALID_UTF8, 0);
        failure(vastitas_io_token_v1(0, dst), READ_FAULT, 5);
    }
    size_t count = requests;
    Value zero = vastitas_io_read_vec_v1(1, lean_box(0));
    CHECK(!lean_obj_tag(zero) && !lean_sarray_size(vastitas_io_peek_v1(zero)));
    lean_dec(zero);
    failure(vastitas_io_read_v1(0), READ_FAULT, 5);
    failure(vastitas_io_token_v1(1, dst), READ_FAULT, 5);
    failure(vastitas_io_read_vec_v1(0, lean_box(1)), READ_FAULT, 5);
    CHECK(requests == count);
    CHECK(!__builtin_memcmp(lean_string_cstr(vastitas_io_peek_v1(dst)), "saved", 6));
    lean_dec(dst);
}

static void split(void) {
    source = (const unsigned char *)"A\xe3\x81\x82\xe3\x80\x80-22 \xe3\x81";
    Value first = vastitas_io_token_v1(0, NULL);
    CHECK(!lean_obj_tag(first));
    Value text = vastitas_io_peek_v1(first);
    CHECK(lean_string_len(text) == 2 && lean_string_size(text) == 5);
    CHECK(!__builtin_memcmp(lean_string_cstr(text), "A\xe3\x81\x82", 4));
    lean_dec(first);
    Value second = vastitas_io_read_v1(1);
    CHECK(!lean_obj_tag(second) && (int64_t)lean_int64_of_int(vastitas_io_peek_v1(second)) == -22);
    lean_dec(second);
    failure(vastitas_io_token_v1(0, NULL), INVALID_UTF8, 11);
    Value end = vastitas_io_token_v1(1, NULL);
    CHECK(!lean_obj_tag(end) && !lean_obj_tag(vastitas_io_peek_v1(end)));
    lean_dec(end);
}

static void output(int inject) {
    fail_output = inject;
    vastitas_io_begin_v1();
    vastitas_io_literal_v1("xy", 2);
    Value first = vastitas_io_end_v1();
    CHECK(!lean_obj_tag(first) && !sent);
    lean_dec(first);
    Value label = lean_mk_string("n");
    Value shown = vastitas_io_show_v1(lean_box(4), label, INTEGER);
    CHECK(!lean_obj_tag(shown) && lean_unbox(vastitas_io_peek_v1(shown)) == 4);
    lean_dec(label);
    lean_dec(shown);
    if (inject) {
        CHECK(sent == 7 && !__builtin_memcmp(written, "xn = 4\n", 7));
        failure(vastitas_io_flush_v1(), WRITE_FAULT, 32);
    } else {
        CHECK(sent == 9 && !__builtin_memcmp(written, "xy\nn = 4\n", 9));
    }
    Value flushed = vastitas_io_flush_v1();
    CHECK(!lean_obj_tag(flushed));
    lean_dec(flushed);
}

int main(int argc, char **argv) {
    CHECK(argc == 2);
    vastitas_initialize_v1();
    vastitas_io_start_v1();
    switch (argv[1][0]) {
    case 'b': case 'd': case 't': sticky(argv[1][0]); break;
    case 's': split(); break;
    case 'w': output(0); break;
    case 'f': output(1); break;
    default: return 1;
    }
    return (int)vastitas_io_finish_v1(lean_box(0));
}
