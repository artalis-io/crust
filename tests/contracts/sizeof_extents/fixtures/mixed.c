#include "sx_alloc.h"

/* Accept: sizeof and the equal literal denote the same extent. */
struct padded { char c; int i; char d; };

int mixed(SxAllocator *allocator)
{
    struct padded *p = sx_malloc(allocator, sizeof(struct padded));
    if (!p)
        return 1;
    sx_free(allocator, p, 12);
    return 0;
}
