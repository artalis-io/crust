#include "sx_alloc.h"

/* Reject: released with the size of a different type. */
struct small { int x; };
struct large { long y; long z; };

int wrong_type(SxAllocator *allocator)
{
    struct small *p = sx_malloc(allocator, sizeof(struct small));
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(struct large));
    return 0;
}
