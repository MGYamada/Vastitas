/* Independent calls to the pinned runtime, including the scalar/heap
 * boundaries. The generated code must borrow both references even if
 * they denote the same integer. */
#define VASTITAS_WITH_LEAN
#include "runtime_abi.h"
#include <assert.h>
#include <stddef.h>
#include <stdio.h>
#ifdef NDEBUG
#error "the exact runtime tests require assertions"
#endif
#ifndef LEAN_MIMALLOC
#error "the pinned small-object allocator is required"
#endif

_Static_assert(sizeof(void *) == 8 && sizeof(lean_object) == 8, "object header");
_Static_assert(offsetof(lean_object, m_rc) == 0, "reference fields");
_Static_assert(LEAN_MAX_SMALL_INT == INT32_MAX && LEAN_MIN_SMALL_INT == INT32_MIN, "Int range");
_Static_assert(LEAN_RC_STICKY == INT32_MIN + 0x10000000, "shared sticky range");

typedef lean_object *Obj;
/* The two target ABIs pass the descriptors differently. These are the
 * sizes, alignments and offsets used by the generated parameter types. */
_Static_assert(sizeof(VStorageLayout) == 40 && _Alignof(VStorageLayout) == 8, "layout ABI");
_Static_assert(offsetof(VStorageLayout, transposed) == 32, "transpose field");
_Static_assert(sizeof(VDiagonal) == 24 && _Alignof(VDiagonal) == 8, "weight ABI");
_Static_assert(offsetof(VDiagonal, bytes) == 8 && offsetof(VDiagonal, uniform) == 16, "weights");
_Static_assert(sizeof(VStorageStats) == 64 && _Alignof(VStorageStats) == 8, "statistics ABI");
_Static_assert(sizeof(VStorageDense) == 64 && offsetof(VStorageDense, start) == 8 &&
               offsetof(VStorageDense, end) == 16 && offsetof(VStorageDense, rows) == 24 &&
               offsetof(VStorageDense, columns) == 32 && offsetof(VStorageDense, leading) == 40 &&
               offsetof(VStorageDense, bytes) == 48 && offsetof(VStorageDense, allocation) == 56 &&
               offsetof(VStorageDense, scalar) == 60 && offsetof(VStorageDense, transposed) == 61, "dense ABI");

static int count(Obj a) { return lean_is_scalar(a) ? 0 : lean_internal_get_rc(a); }

static void equal(Obj actual, Obj expected, int nat) {
    assert(nat ? lean_nat_eq(actual, expected) : lean_int_eq(actual, expected));
    lean_dec(actual);
    lean_dec(expected);
}

#define CHECK(kind, natural, division) do { \
    int ac = count(a), bc = count(b); \
    equal(vastitas_##kind##_add_v1(a,b), lean_##kind##_add(a,b), natural); \
    equal(vastitas_##kind##_sub_v1(a,b), lean_##kind##_sub(a,b), natural); \
    equal(vastitas_##kind##_mul_v1(a,b), lean_##kind##_mul(a,b), natural); \
    equal(vastitas_##kind##_div_v1(a,b), division(a,b), natural); \
    assert(vastitas_##kind##_eq_v1(a,b) == lean_##kind##_eq(a,b)); \
    assert(vastitas_##kind##_ne_v1(a,b) == !lean_##kind##_eq(a,b)); \
    assert(vastitas_##kind##_lt_v1(a,b) == lean_##kind##_lt(a,b)); \
    assert(vastitas_##kind##_le_v1(a,b) == lean_##kind##_le(a,b)); \
    assert(vastitas_##kind##_gt_v1(a,b) == lean_##kind##_lt(b,a)); \
    assert(vastitas_##kind##_ge_v1(a,b) == lean_##kind##_le(b,a)); \
    Obj pair = vastitas_##kind##_pair_v1(a,b); \
    assert(lean_ctor_num_objs(pair) == 2 && lean_obj_tag(pair) == 0); \
    assert(lean_ctor_get(pair,0) == a && lean_ctor_get(pair,1) == b); \
    Obj x = vastitas_##kind##_pair_first_v1(pair); \
    Obj y = vastitas_##kind##_pair_second_v1(pair); \
    vastitas_release_v1(pair); \
    assert(x == a && y == b); \
    if (!lean_is_scalar(a)) assert(count(a) == ac + 1 + (a == b)); \
    lean_dec(x); lean_dec(y); \
    assert(count(a) == ac && count(b) == bc); \
} while (0)

int main(void) {
    vastitas_initialize_v1();
    const char *values[] = {"0","1","2","7","2147483647","2147483648","4294967295",
        "9223372036854775807","9223372036854775808","18446744073709551615",
        "1267650600228229401496703205377","-1","-3","-2147483648","-2147483649",
        "-9223372036854775808","-1267650600228229401496703205377"};
    enum { all = sizeof(values) / sizeof(*values), positive = 11 };
    for (unsigned i = 0; i < all; ++i) {
        Obj a = vastitas_int_decimal_v1(values[i]);
        equal(lean_cstr_to_int(values[i]), vastitas_int_decimal_v1(values[i]), 0);
        equal(vastitas_int_neg_v1(a), lean_int_neg(a), 0);
        for (unsigned j = 0; j < all; ++j) {
            Obj b = i == j ? a : vastitas_int_decimal_v1(values[j]);
            CHECK(int,0,lean_int_ediv);
            if (i != j) lean_dec(b);
        }
        if (i <= 7) assert(vastitas_extent_v1(a) == lean_int64_of_int(a));
        Obj low = lean_int_emod(a, lean_int_to_int(256));
        assert(vastitas_exit_status_v1(a) == lean_unbox(low));
        lean_dec(low);
    }
    for (unsigned i = 0; i < positive; ++i) {
        Obj a = vastitas_nat_decimal_v1(values[i]);
        equal(vastitas_nat_decimal_v1(values[i]), lean_cstr_to_nat(values[i]), 1);
        Obj signed_a = vastitas_nat_to_int_v1(a);
        for (unsigned j = 0; j < all; ++j) {
            Obj x = vastitas_int_decimal_v1(values[j]);
            equal(vastitas_nat_int_div_v1(a,x), lean_int_ediv(signed_a,x), 0);
            equal(vastitas_int_nat_div_v1(x,a), lean_int_ediv(x,signed_a), 0);
            lean_dec(x);
            if (j >= positive) continue;
            Obj b = i == j ? a : vastitas_nat_decimal_v1(values[j]);
            CHECK(nat,1,lean_nat_div);
            if (i != j) lean_dec(b);
        }
        equal(signed_a,lean_cstr_to_int(values[i]),0);
        vastitas_release_v1(a);
    }
    Obj shared = lean_cstr_to_nat(values[10]);
    lean_mark_mt(shared);
    int rc = count(shared);
    vastitas_retain_v1(shared);
    assert(count(shared) == rc - 1);
    vastitas_release_v1(shared);
    assert(count(shared) == rc);
    lean_dec(shared);
    puts("integer boundaries, mixed division, shared ownership and pair projections passed");
}
