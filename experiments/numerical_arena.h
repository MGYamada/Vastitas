/* Test-only view into the LP64 arena for poisoning, lifetime observations
 * and counter-overflow injection. The observer macros select the renamed
 * implementations in a private copy of the generated runtime. */
#include "../lean-kernel/native/storage.h"
#include <stddef.h>
#include <float.h>
#include <limits.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    unsigned char *data;
    uint64_t capacity;
    uint8_t scalar, issued, live;
} Buffer;
struct VStorageArena {
    Buffer *buffers;
    uint32_t count;
    uint8_t closed;
    uint64_t budget;
    VStorageStats stats;
};
_Static_assert(sizeof(Buffer) == 24 && sizeof(VStorageArena) == 88 &&
               offsetof(VStorageArena, stats) == 24, "observer arena layout");
static Buffer *lookup(VStorageArena *a, uint32_t id) {
    return a && !a->closed && id < a->count && a->buffers[id].live ? &a->buffers[id] : NULL;
}
