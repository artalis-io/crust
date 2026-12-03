#include "sx_alloc.h"

/* Accept: internal padding after `c` and trailing padding after `d`. */
struct padded { char c; int i; char d; };

int padding(SxAllocator *allocator)
{
    struct padded *p = sx_malloc(allocator, sizeof(struct padded));
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(struct padded));
    return 0;
}
