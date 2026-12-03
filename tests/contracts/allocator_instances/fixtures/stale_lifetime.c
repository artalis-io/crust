#include <keel/allocator.h>

/* Reject: the release uses the extent of a retired lifetime of the same variable. */
int stale_lifetime(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    kl_free(allocator, first, 16);
    first = kl_malloc(allocator, 32);
    if (!first)
        return 2;
    kl_free(allocator, first, 16);
    return 0;
}
