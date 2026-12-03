#include "sx_alloc.h"

/* Reject: the release size counts the members but not the padding. */
struct padded { char c; int i; char d; };

int padding_ignored(SxAllocator *allocator)
{
    struct padded *p = sx_malloc(allocator, sizeof(struct padded));
    if (!p)
        return 1;
    sx_free(allocator, p, 6);
    return 0;
}
