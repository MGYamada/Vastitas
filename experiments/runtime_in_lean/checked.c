/* The generated runtime and the former C implementation, in one process.
 * A run owns its own arena. All timed calls use the same call sites and
 * prefaulted inputs, and both arms are checked before either one is timed. */
#define _POSIX_C_SOURCE 200809L
#define VASTITAS_WITH_LEAN
#include "runtime_abi.h"
#include <assert.h>
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>
#ifdef NDEBUG
#error "checked comparisons require assertions"
#endif

typedef lean_object *Obj;
#define API(F) \
    F(vstorage_new) F(vstorage_delete) F(vstorage_allocate) F(vstorage_drop) F(vstorage_stats) \
    F(vstorage_prepare_dense) F(vstorage_store) F(vstorage_expect) F(vstorage_expect_message) \
    F(vstorage_fill) F(vstorage_copy) F(vstorage_pack3) F(vstorage_regroup3) \
    F(vq_storage_exchange) F(vdiagonal_scale) F(vdiagonal_adjoint) \
    F(vastitas_retain_v1) F(vastitas_release_v1) F(vastitas_nat_add_v1) F(vastitas_nat_sub_v1) \
    F(vastitas_int_mul_v1) F(vastitas_int_div_v1) F(vastitas_nat_to_int_v1) F(vastitas_int_lt_v1) \
    F(vastitas_nat_pair_v1) F(vastitas_nat_pair_first_v1) F(vastitas_print_v1) \
    F(vastitas_output_finish_v1) F(vastitas_primitive_indexed_v1) F(vastitas_primitive_nat_v1)
#define FIELD(name) __typeof__(name) *name;
#define PROTOTYPE(name) extern __typeof__(name) reference_##name;
#define REF(name) reference_##name,
#define GEN(name) name,
typedef struct { API(FIELD) } Runtime;
API(PROTOTYPE)
static const Runtime reference = { API(REF) }, generated = { API(GEN) };

typedef enum {
    ALLOCATE, STORE, EXPECT, MESSAGE, CELL_LOAD, CELL_STORE, CELL_FILL, FILL, COPY, PACK, REGROUP, SCALE, ADJOINT,
    SMALL, BIG, SUB, MUL, DIV, COMPARE, CONVERT, RETAIN, PAIR, PRINT, PRIMITIVE
} Kind;

typedef struct {
    const Runtime *rt;
    VStorageArena *arena;
    VStorageLayout full, padded;
    uint8_t scalar;
    uint64_t n, capacity, one, two;
    Obj a, b, small, other;
    _Alignas(16) uint8_t slot[16];
    char message[VSTORAGE_EXPECT_MESSAGE_BYTES];
} Inputs;

static Inputs prepare(const Runtime *rt, uint8_t scalar, uint64_t n) {
    Inputs s = {.rt = rt, .scalar = scalar, .n = n, .capacity = (n + 3) * n,
                .padded = {0, n, n, n + 3, 0}, .full = {0, n + 3, n, n + 3, 0},
                .one = scalar < VS_F32 ? 0x3ff0000000000000ull : 0x3f800000,
                .two = scalar < VS_F32 ? 0x4000000000000000ull : 0x40000000,
                .a = lean_cstr_to_nat("1267650600228229401496703205376"),
                .b = lean_cstr_to_nat("1267650600228229401496703205377"),
                .small = lean_box(123456789), .other = lean_box(987654321)};
    for (unsigned i = 0; i < sizeof(s.slot); ++i) s.slot[i] = (uint8_t)(0xa0 + i);
    s.arena = rt->vstorage_new(INT64_MAX);
    assert(s.arena);
    for (uint32_t id = 0; id < 2; ++id) {
        assert(rt->vstorage_allocate(s.arena, id, scalar, s.capacity) == VS_OK);
        assert(rt->vstorage_fill(s.arena, id, s.full, scalar, id ? 0 : s.one, s.one) == VS_OK);
    }
    assert(rt->vstorage_store(s.arena, 0, s.padded, n-1, 1, scalar, s.two, s.two) == VS_OK);
    return s;
}

static void discard(Inputs *s) {
    s->rt->vstorage_delete(s->arena);
    lean_dec(s->a);
    lean_dec(s->b);
}

/* No selection of candidate or operation in the repeated body. Only
 * status accumulation and consumption of the result are charged. */
__attribute__((noinline))
static uint64_t repeat(Kind kind, Inputs *s, uint64_t calls) {
    const Runtime *r = s->rt;
    VStorageArena *a = s->arena;
    const uint64_t n = s->n;
    const uint8_t scalar = s->scalar;
    const VStorageLayout p = s->padded, vector = {0, n*n, 1, n*n, 0};
    const uint64_t bits = 0x4000000000000000ull;
    const VDiagonal weight = {(const uint8_t *)&bits, sizeof(bits), 1};
    uint32_t status = 0;
    uint64_t sink = 0;
#define REPEAT for (uint64_t i = 0; i < calls; ++i)
#define STATUS(op) REPEAT status |= (op); break
#define CONSUME(op) REPEAT { Obj x = (op); sink += lean_is_scalar(x) ? lean_unbox(x) : 1; lean_dec(x); } break
    switch (kind) {
    case ALLOCATE:
        REPEAT {
            VStorageArena *arena = r->vstorage_new(INT64_MAX);
            assert(arena);
            status |= r->vstorage_allocate(arena, 0, scalar, s->capacity);
            status |= r->vstorage_drop(arena, 0);
            r->vstorage_delete(arena);
        }
        break;
    case STORE: STATUS(r->vstorage_store(a, 1, p, 1, 2, scalar, s->two, s->one));
    case EXPECT: STATUS(r->vstorage_expect(a, 0, p, 1, 2, scalar, s->one, s->one));
    case MESSAGE: {
        const uint64_t actual[] = {s->one, s->two}, expected[] = {s->two, s->one};
        REPEAT sink += r->vstorage_expect_message(s->message, sizeof(s->message), 17, 23, scalar, actual, expected);
        assert(sink);
        break;
    }
    case CELL_LOAD: STATUS(r->vq_storage_exchange(a, 0, 0, n, n, n+3, 1, 1, n-1, scalar, 2, s->slot));
    case CELL_STORE: STATUS(r->vq_storage_exchange(a, 1, 0, n, n, n+3, 1, 2, 1, scalar, 1, s->slot));
    case CELL_FILL: STATUS(r->vq_storage_exchange(a, 1, 0, n, n, n+3, 0, 0, 0, scalar, 0, s->slot));
    case FILL: STATUS(r->vstorage_fill(a, 1, p, scalar, s->two, s->two));
    case COPY: STATUS(r->vstorage_copy(a, 0, p, 1, p));
    case PACK: {
        VStorageLayout dst = {0, n*4, n/4, n*4, 0};
        STATUS(r->vstorage_pack3(a, 0, p, 1, dst, n, n/4, 4));
    }
    case REGROUP: {
        VStorageLayout dst = {0, n/4, n*4, n/4, 0};
        STATUS(r->vstorage_regroup3(a, 0, p, 1, dst, n, n/4, 4, 21, 19));
    }
    case SCALE: STATUS(r->vdiagonal_scale(a, 0, vector, 1, vector, weight, 1));
    case ADJOINT: STATUS(r->vdiagonal_adjoint(a, 0, p, 1, p, weight, weight, 1));
    case SMALL: CONSUME(r->vastitas_nat_add_v1(s->small, s->other));
    case BIG: CONSUME(r->vastitas_nat_add_v1(s->a, s->b));
    case SUB: CONSUME(r->vastitas_nat_sub_v1(s->a, s->b));
    case MUL: CONSUME(r->vastitas_int_mul_v1(s->a, s->b));
    case DIV: CONSUME(r->vastitas_int_div_v1(s->b, s->a));
    case COMPARE: REPEAT sink += r->vastitas_int_lt_v1(s->a, s->b); break;
    case CONVERT: CONSUME(r->vastitas_nat_to_int_v1(s->a));
    case RETAIN: REPEAT { r->vastitas_retain_v1(s->a); r->vastitas_release_v1(s->a); } break;
    case PAIR:
        REPEAT {
            Obj pair = r->vastitas_nat_pair_v1(s->a, s->a);
            Obj x = r->vastitas_nat_pair_first_v1(pair);
            lean_dec(pair);
            sink += x == s->a;
            lean_dec(x);
        }
        break;
    case PRINT:
        REPEAT r->vastitas_print_v1(NULL, 0, 1, s->a, 0);
        status |= r->vastitas_output_finish_v1(0);
        break;
    case PRIMITIVE:
        /* PrimitiveCall.descriptor and .dimension. The runtime is initialized once. */
        REPEAT {
            Obj object = r->vastitas_primitive_indexed_v1("0", 1u, 1u, s->small);
            Obj size = r->vastitas_primitive_nat_v1("4", 1u, 6u, object);
            lean_dec(object);
            sink += lean_unbox(size);
            lean_dec(size);
        }
        break;
    }
    assert(!status);
    return sink;
}

/* For timing, a heap result costs only a tag test and a release. Compare
 * its entire value once before either arm is timed. */
static Obj arithmetic(Kind kind, Inputs *s) {
    const Runtime *r = s->rt;
    switch (kind) {
    case BIG: return r->vastitas_nat_add_v1(s->a, s->b);
    case SUB: return r->vastitas_nat_sub_v1(s->a, s->b);
    case MUL: return r->vastitas_int_mul_v1(s->a, s->b);
    case DIV: return r->vastitas_int_div_v1(s->b, s->a);
    case CONVERT: return r->vastitas_nat_to_int_v1(s->a);
    default: abort();
    }
}

static void compare(Inputs *c, Inputs *g, Kind kind) {
    if ((kind >= BIG && kind <= DIV) || kind == CONVERT) {
        Obj x = arithmetic(kind, c), y = arithmetic(kind, g);
        assert(kind <= SUB ? lean_nat_eq(x, y) : lean_int_eq(x, y));
        lean_dec(x);
        lean_dec(y);
    }
    uint64_t left = repeat(kind, c, 1), right = repeat(kind, g, 1);
    assert(left == right);
    if (kind == PRIMITIVE) assert(left == 123456789);
    if (kind == SMALL) assert(left == 1111111110);
    if (kind == PAIR) assert(left == 1);
    assert(lean_internal_get_rc(c->a) == 1 && lean_internal_get_rc(g->a) == 1);
    assert(lean_internal_get_rc(c->b) == 1 && lean_internal_get_rc(g->b) == 1);
    if (kind == MESSAGE) assert(!strcmp(c->message, g->message));
    if (kind >= CELL_LOAD && kind <= CELL_FILL) {
        assert(!memcmp(c->slot, g->slot, sizeof(c->slot)));
        size_t written = kind == CELL_LOAD ? vstorage_element_bytes(c->scalar) : 0;
        for (size_t i = written; i < sizeof(c->slot); ++i) assert(c->slot[i] == 0xa0 + i);
        if (kind == CELL_LOAD) {
            size_t bytes = vstorage_component_bytes(c->scalar);
            assert(!memcmp(c->slot, &c->two, bytes));
            if (vstorage_is_complex(c->scalar)) assert(!memcmp(c->slot + bytes, &c->two, bytes));
        }
    }
    if (kind <= ADJOINT) {
        VStorageDense x, y;
        uint32_t id = kind == CELL_LOAD ? 0 : 1;
        assert(c->rt->vstorage_prepare_dense(c->arena, id, c->full, &x) == VS_OK);
        assert(g->rt->vstorage_prepare_dense(g->arena, id, g->full, &y) == VS_OK);
        assert(x.bytes == y.bytes && !memcmp(x.data, y.data, x.bytes));
        if (kind == CELL_STORE || kind == CELL_FILL) {
            size_t width = vstorage_element_bytes(c->scalar);
            size_t index = kind == CELL_STORE ? 1 + 2 * (c->n + 3) : 0;
            assert(!memcmp((uint8_t *)x.data + index * width, c->slot, width));
        }
        VStorageStats a = c->rt->vstorage_stats(c->arena), b = g->rt->vstorage_stats(g->arena);
        assert(a.data_allocations == b.data_allocations && a.data_frees == b.data_frees);
        assert(a.live_bytes == b.live_bytes && a.peak_bytes == b.peak_bytes);
        assert(a.written_bytes == b.written_bytes && a.copied_bytes == b.copied_bytes);
        assert(a.metadata_allocations == b.metadata_allocations && a.metadata_bytes == b.metadata_bytes);
    }
}

static uint64_t now(void) {
    struct timespec t;
    assert(!clock_gettime(CLOCK_MONOTONIC, &t));
    return (uint64_t)t.tv_sec * 1000000000 + (uint64_t)t.tv_nsec;
}

static uint64_t timed(Kind kind, Inputs *s, uint64_t calls) {
    const uint64_t begin = now();
    repeat(kind, s, calls);
    return now() - begin;
}

static void measure(FILE *out, Kind kind, uint8_t scalar, uint64_t n, int rounds) {
    static const char *names[] = {"allocate-drop", "store", "expect", "message",
        "cell-load", "cell-store", "cell-fill", "fill", "copy",
        "pack3", "regroup3", "scale", "adjoint", "nat-add-small", "nat-add-big", "nat-sub",
        "int-mul", "int-div", "int-lt", "nat-to-int", "retain-release", "pair-project", "print", "primitive"};
    Inputs c = prepare(&reference, scalar, n), g = prepare(&generated, scalar, n);
    compare(&c, &g, kind);
    uint64_t calls = 1;
    if (rounds > 1) {
        /* Calibrate both arms equally. Short-circuiting the second timer
         * gives only one allocator and instruction path a full warm-up. */
        for (;;) {
            uint64_t x = timed(kind, &c, calls);
            uint64_t y = timed(kind, &g, calls);
            if (x >= 2000000 && y >= 2000000) break;
            assert(calls <= UINT64_MAX / 2);
            calls *= 2;
        }
    }
    fprintf(out, "{\"case\":\"%s\",\"scalar\":%u,\"n\":%" PRIu64 ",\"calls\":%" PRIu64 ",\"nanoseconds\":[",
            names[kind], scalar, n, calls);
    for (int i = 0; i < rounds; ++i) {
        uint64_t x, y;
        if (i % 2 == 0) { x = timed(kind, &c, calls); y = timed(kind, &g, calls); }
        else { y = timed(kind, &g, calls); x = timed(kind, &c, calls); }
        fprintf(out, "%s{\"c\":%" PRIu64 ",\"runtime\":%" PRIu64 "}", i ? "," : "", x, y);
    }
    fputs("]}\n", out);
    discard(&c);
    discard(&g);
}

int main(int argc, char **argv) {
    assert(argc == 2);
    int rounds = atoi(argv[1]);
    assert(rounds > 0);
    vastitas_initialize_primitives_v1();
    /* Compare the complete printed lines before timing buffered writes. */
    Inputs c = prepare(&reference, VS_F64, 8), g = prepare(&generated, VS_F64, 8);
    compare(&c, &g, PRINT);
    discard(&c);
    discard(&g);
    assert(!fflush(stdout));
    FILE *out = fdopen(dup(STDOUT_FILENO), "w");
    assert(out && freopen("/dev/null", "w", stdout));
    for (uint8_t scalar = VS_F64; scalar <= VS_COMPLEX_F32; ++scalar) {
        for (Kind k = ALLOCATE; k <= ADJOINT; ++k) {
            measure(out, k, scalar, 8, rounds);
            if (k >= CELL_FILL) measure(out, k, scalar, 128, rounds);
        }
    }
    for (Kind k = SMALL; k <= PRIMITIVE; ++k) measure(out, k, VS_F64, 8, rounds);
    return fclose(out) != 0;
}
