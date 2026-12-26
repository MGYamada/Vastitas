#ifndef VASTITAS_FFI_RESULT_H
#define VASTITAS_FFI_RESULT_H

#include <lean/lean.h>
#include "storage.h"

/* Immutable IO Unit success shared by the storage and numerical FFI. Errors
 * and results carrying owned values must keep their ordinary fresh results. */
LEAN_EXPORT lean_obj_res vastitas_io_unit_success(void);

/* The IO Unit result of a native operation: the shared success, or an error
 * with the fixed text of the status. */
static inline lean_obj_res vastitas_status_result(VStorageStatus status) {
    if (status == VS_OK) return vastitas_io_unit_success();
    return lean_io_result_mk_error(lean_mk_io_user_error(lean_mk_string(vstorage_error(status))));
}

#endif
