/* Plain C baseline for ordinal composition of the six permutations of three points. */
#include <stdint.h>

uint32_t vq_lookup2(uint32_t g, uint32_t f) {
    static const uint32_t composition[6][6] = {
        {0, 1, 2, 3, 4, 5}, {1, 0, 4, 5, 2, 3}, {2, 3, 0, 1, 5, 4},
        {3, 2, 5, 4, 0, 1}, {4, 5, 1, 0, 3, 2}, {5, 4, 3, 2, 1, 0},
    };
    return g < 6 && f < 6 ? composition[g][f] : UINT32_MAX;
}
