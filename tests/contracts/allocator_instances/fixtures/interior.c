#include <keel/allocator.h>

/* Reject: an interior pointer is not the allocation base. */
int interior(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    kl_free(allocator, (char *)first + 8, 16);
    return 0;
}
