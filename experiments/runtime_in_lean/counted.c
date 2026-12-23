/* The C that Lean generates, with a count of its runtime events. The compiler
 * calls the hook at the entry of each function, also of the inline functions
 * of lean.h. The two renamed functions are not inline. */
#define lean_alloc_object counted_alloc_object
#define lean_copy_sarray_nonlinear counted_copy_sarray
#include "Ordinary.c"
#undef lean_alloc_object
#undef lean_copy_sarray_nonlinear
#include "arms.h"

extern lean_object *lean_alloc_object(size_t size);
extern lean_object *lean_copy_sarray_nonlinear(lean_object *array, size_t capacity);
Counts counts;

__attribute__((no_instrument_function)) lean_object *counted_alloc_object(size_t size) {
    ++counts.allocations;
    return lean_alloc_object(size);
}

__attribute__((no_instrument_function)) lean_object *counted_copy_sarray(lean_object *array, size_t capacity) {
    ++counts.copies;
    return lean_copy_sarray_nonlinear(array, capacity);
}

__attribute__((no_instrument_function)) void __cyg_profile_func_enter(void *function, void *caller) {
    (void)caller;
    counts.checks += function == (void *)lean_is_exclusive;
    counts.retains += function == (void *)lean_inc_ref;
    counts.releases += function == (void *)lean_dec_ref;
    counts.allocations += function == (void *)lean_alloc_small_object;
}

__attribute__((no_instrument_function)) void __cyg_profile_func_exit(void *function, void *caller) {
    (void)function;
    (void)caller;
}
