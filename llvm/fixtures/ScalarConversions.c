/* Exercise the production ABI on independent inputs in both directions.
   A round trip alone could hide errors in the two conversion functions. */
#define VASTITAS_WITH_LEAN 1
#include "runtime_abi.h"
#include <inttypes.h>
#include <stdio.h>
#include <string.h>

static int owned(lean_object *value) {
    return lean_is_scalar(value) || lean_internal_get_rc(value) == 1;
}

int main(void) {
    unsigned width;
    char mode, digits[1300];
    uint64_t bits;
    unsigned row = 0;
    vastitas_initialize_v1();
    while (scanf(" %c %u %" SCNx64 " %1299s", &mode, &width, &bits, digits) == 4) {
        ++row;
        lean_object *n = vastitas_int_decimal_v1(digits);
        int good = 0;
        if (mode == 'r') {
            if (width == 32) {
                float x = vastitas_f32_of_int_v1(n);
                uint32_t actual;
                memcpy(&actual, &x, sizeof actual);
                good = actual == bits;
            } else {
                double x = vastitas_f64_of_int_v1(n);
                uint64_t actual;
                memcpy(&actual, &x, sizeof actual);
                good = actual == bits;
            }
        } else {
            lean_object *actual;
            if (width == 32) {
                uint32_t raw = (uint32_t)bits;
                float x;
                memcpy(&x, &raw, sizeof x);
                actual = vastitas_floor_f32_v1(x);
            } else {
                double x;
                memcpy(&x, &bits, sizeof x);
                actual = vastitas_floor_f64_v1(x);
            }
            good = owned(actual) && lean_int_dec_eq(n, actual);
            vastitas_release_v1(actual);
        }
        if (!good || !owned(n)) {
            fprintf(stderr, "row %u: %c F%u %" PRIx64 " %s\n", row, mode, width, bits, digits);
            return 1;
        }
        vastitas_release_v1(n);
    }
    printf("%u\n", row);
    return 0;
}
