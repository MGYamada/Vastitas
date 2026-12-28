/* The operations of the three candidates. Every pointer is to elements of
 * eight bytes. A Lean object holds its elements after its header. */
#ifndef RUNTIME_IN_LEAN_ARMS_H
#define RUNTIME_IN_LEAN_ARMS_H
#include <lean/lean.h>
#include <stdint.h>

#define PREPARED(arm)                                                                                       \
    void arm##_copy(const double *, double *, uint64_t, uint64_t, uint64_t, uint64_t);                       \
    void arm##_transpose(const double *, double *, uint64_t, uint64_t, uint64_t, uint64_t);                  \
    void arm##_multiply(const double *, const double *, double *, uint64_t);                                 \
    uint32_t arm##_view(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
PREPARED(c)
PREPARED(direct)
lean_obj_res vastitas_nat_add_v1(b_lean_obj_arg, b_lean_obj_arg);
lean_obj_res direct_nat_add(b_lean_obj_arg, b_lean_obj_arg);
lean_obj_res separate_nat_add(b_lean_obj_arg, b_lean_obj_arg);

/* An exported Lean function owns each object that it receives. */
lean_obj_res ordinary_copy(lean_obj_arg, lean_obj_arg, size_t, size_t, size_t, size_t);
lean_obj_res ordinary_transpose(lean_obj_arg, lean_obj_arg, size_t, size_t, size_t, size_t);
lean_obj_res ordinary_blocks(lean_obj_arg, lean_obj_arg, size_t, size_t, size_t, size_t);
lean_obj_res ordinary_product(lean_obj_arg, lean_obj_arg, lean_obj_arg, lean_obj_arg, size_t);
uint32_t ordinary_view(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t);
lean_obj_res ordinary_nat_add(lean_obj_arg, lean_obj_arg);

/* The events of the generated C, in the counting build only. */
typedef struct { uint64_t checks, retains, releases, allocations, copies; } Counts;
extern Counts counts;
#endif
