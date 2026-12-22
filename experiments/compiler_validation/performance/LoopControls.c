/* The C programs that loops.py compares with the loops of Vastitas (#411).

   EXACT 1 computes with the integers of the Lean runtime, as a Vastitas program
   does: one word while a value is small and a heap number beyond. The code owns
   each value once and inlines the small cases of lean.h.
   EXACT 0 computes with 64-bit machine integers. The values of these workloads
   fit, but the program would be wrong for larger ones, so it is a reference and
   no equivalent.

   CASE selects the workload, N its iterations and EXPECTED its result. */
#include <stdint.h>
#include <stdlib.h>
#if EXACT
#include <lean/lean.h>
extern void lean_initialize_runtime_module(void);

typedef lean_object *integer;

/* Replace the owned value of *place. */
static inline void set(integer *place, integer value) {
    lean_dec(*place);
    *place = value;
}
#endif

#if CASE == 0 /* the sum of the squares of 1 to N in Int */
#if EXACT
static integer run(void) {
    integer sum = lean_int64_to_int(0), one = lean_int64_to_int(1), last = lean_int64_to_int(N);
    for (integer k = lean_int64_to_int(1);;) {
        if (!lean_int_le(k, last)) {
            lean_dec(k);
            lean_dec(last);
            return sum;
        }
        integer square = lean_int_mul(k, k);
        set(&sum, lean_int_add(sum, square));
        lean_dec(square);
        set(&k, lean_int_add(k, one));
    }
}
#else
static int64_t run(void) {
    int64_t sum = 0;
    for (int64_t k = 1; k <= N; k++) sum += k * k;
    return sum;
}
#endif

#elif CASE == 1 /* the primes below N, by trial division in Nat */
#if EXACT
static integer smallest_divisor(integer n) {
    integer d = lean_unsigned_to_nat(2), one = lean_unsigned_to_nat(1);
    for (;;) {
        if (lean_nat_dec_le(n, d)) {
            lean_dec(d);
            lean_inc(n);
            return n;
        }
        integer quotient = lean_nat_div(n, d), product = lean_nat_mul(quotient, d);
        int divides = lean_nat_dec_eq(product, n);
        lean_dec(product);
        lean_dec(quotient);
        if (divides) return d;
        set(&d, lean_nat_add(d, one));
    }
}
static integer run(void) {
    integer count = lean_unsigned_to_nat(0), one = lean_unsigned_to_nat(1), last = lean_unsigned_to_nat(N);
    for (integer k = lean_unsigned_to_nat(2);;) {
        if (!lean_nat_dec_lt(k, last)) {
            lean_dec(k);
            lean_dec(last);
            return count;
        }
        integer d = smallest_divisor(k);
        if (lean_nat_dec_eq(d, k)) set(&count, lean_nat_add(count, one));
        lean_dec(d);
        set(&k, lean_nat_add(k, one));
    }
}
#else
static uint64_t smallest_divisor(uint64_t n) {
    for (uint64_t d = 2;; d++) {
        if (d >= n) return n;
        if (n / d * d == n) return d;
    }
}
static int64_t run(void) {
    int64_t count = 0;
    for (uint64_t k = 2; k < N; k++) count += smallest_divisor(k) == k;
    return count;
}
#endif

#elif CASE == 2 /* N steps of (a, b) -> (2a + b, a + b) modulo 64 in Int */
#if EXACT
static integer reduce(integer x /* owned */, integer modulus) {
    integer quotient = lean_int_ediv(x, modulus), multiple = lean_int_mul(quotient, modulus);
    integer result = lean_int_sub(x, multiple);
    lean_dec(multiple);
    lean_dec(quotient);
    lean_dec(x);
    return result;
}
static integer run(void) {
    integer a = lean_int64_to_int(1), b = lean_int64_to_int(0);
    integer two = lean_int64_to_int(2), modulus = lean_int64_to_int(64);
    for (size_t step = 0; step < N; step++) {
        integer twice = lean_int_mul(two, a), first = lean_int_add(twice, b), second = lean_int_add(a, b);
        lean_dec(twice);
        set(&a, reduce(first, modulus));
        set(&b, reduce(second, modulus));
    }
    integer scaled = lean_int_mul(a, modulus), result = lean_int_add(scaled, b);
    lean_dec(scaled);
    lean_dec(a);
    lean_dec(b);
    return result;
}
#else
static int64_t run(void) {
    int64_t a = 1, b = 0;
    for (int64_t step = 0; step < N; step++) {
        int64_t first = 2 * a + b, second = a + b;
        a = first % 64;
        b = second % 64;
    }
    return a * 64 + b;
}
#endif
#endif

int main(void) {
#if EXACT
    lean_initialize_runtime_module();
    integer value = run();
#if CASE == 1
    integer expected = lean_cstr_to_nat(EXPECTED);
    int equal = lean_nat_dec_eq(value, expected);
#else
    integer expected = lean_cstr_to_int(EXPECTED);
    int equal = lean_int_eq(value, expected);
#endif
    lean_dec(expected);
    lean_dec(value);
    return !equal;
#else
    return run() != strtoll(EXPECTED, 0, 10);
#endif
}
