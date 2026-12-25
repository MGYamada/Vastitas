#include <lean/lean.h>

/* An extent of storage. The caller has tested that it is a signed native size. */
uint64_t vastitas_extent_v1(b_lean_obj_arg value) { return lean_int64_of_int(value); }
