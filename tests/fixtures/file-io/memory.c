#include <stddef.h>

/* No host has a limit at which each kind of owner fails, so the runtime under
 * test gets no block above this size. */
void *mi_malloc(size_t size);

void *fixture_mi_malloc(size_t size) {
    return size > 20000 ? NULL : mi_malloc(size);
}
