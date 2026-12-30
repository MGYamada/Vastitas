/* Untimed ABI check. Read the same corpus in one batch or one element
   at a time. Check every value before looking for the trailing token. */
#include "host.h"
extern void vastitas_initialize_v1(void);

static int64_t sample(size_t i) {
    if (i % 8192 == 0) return INT64_MIN;
    if (i % 8192 == 1) return INT64_MAX;
    return (int64_t)((i * 104729) % 2000003) - 1000001;
}

/* The unbounded data set cubes the two sentinels in each block.
   Construct the expected values arithmetically, without a decimal reader
   or a truncating conversion back to a machine word. */
static Value expected(size_t i, unsigned bounded) {
    Value x = lean_int64_to_int(sample(i));
    if (bounded || i % 8192 >= 2) return x;
    Value square = lean_int_mul(x, x);
    Value cube = lean_int_mul(x, square);
    lean_dec(square);
    lean_dec(x);
    return cube;
}

int main(int argc, char **argv) {
    if (argc != 3) return 10;
    unsigned bounded = !__builtin_strcmp(argv[2], "I64");
    if (!bounded && __builtin_strcmp(argv[2], "Int")) return 11;
    if (__builtin_strcmp(argv[1], "vector") && __builtin_strcmp(argv[1], "single")) return 12;
    vastitas_initialize_v1();
    vastitas_io_start_v1();
    Value count = vastitas_io_read_v1(0);
    if (lean_obj_tag(count)) return 1;
    Value length = vastitas_io_peek_v1(count);
    if (!lean_is_scalar(length) || lean_scalar_to_int64(length) < 0) return 2;
    size_t n = lean_unbox(length);
    unsigned batched = argv[1][0] == 'v';
    Value batch = batched ? vastitas_io_read_vec_v1(bounded, length) : NULL;
    if (batched && lean_obj_tag(batch)) return 3;
    Value xs = batched ? vastitas_io_peek_v1(batch) : NULL;
    if (batched && lean_unbox(vastitas_io_length_v1(xs)) != n) return 4;
    for (size_t i = 0; i < n; ++i) {
        Value item = batched ? vastitas_io_at_v1(xs, lean_box(i)) : vastitas_io_read_v1(bounded);
        if (lean_obj_tag(item) != batched) return 5;
        Value want = expected(i, bounded);
        if (!lean_int_dec_eq(vastitas_io_peek_v1(item), want)) return 6;
        lean_dec(want);
        lean_dec(item);
    }
    if (batched) lean_dec(batch);
    lean_dec(count);
    Value tail = vastitas_io_token_v1(0, NULL);
    if (lean_obj_tag(tail)) return 7;
    Value end = vastitas_io_peek_v1(tail);
    if (lean_string_size(end) != 4 || __builtin_memcmp(lean_string_cstr(end), "END", 3)) return 8;
    lean_dec(tail);
    Value eof = vastitas_io_token_v1(1, NULL);
    if (lean_obj_tag(eof) || lean_obj_tag(vastitas_io_peek_v1(eof))) return 9;
    lean_dec(eof);
    return vastitas_io_finish_v1(lean_box(0));
}
