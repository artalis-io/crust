#include "sx_alloc.h"

/* Refuse: storage sized for `small` is used as `large`, and the store to `z`
 * is out of bounds. Accesses through allocations are outside this route. */
struct small { int x; };
struct large { long y; long z; };

int undersized_access(SxAllocator *allocator)
{
    struct large *p = sx_malloc(allocator, sizeof(struct small));
    if (!p)
        return 1;
    p->z = 1;
    sx_free(allocator, p, sizeof(struct small));
    return 0;
}
