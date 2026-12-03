#include "sx_alloc.h"

/* Accept: a nested record placed at its own alignment. */
struct inner { short s; char c; };
struct outer { char tag; struct inner in; double d; };

int nested(SxAllocator *allocator)
{
    struct outer *p = sx_malloc(allocator, sizeof(struct outer));
    if (!p)
        return 1;
    sx_free(allocator, p, sizeof(struct outer));
    return 0;
}
