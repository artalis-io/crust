#include <keel/allocator.h>

/* Reject: the same lifetime is released twice. */
int double_release(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    kl_free(allocator, first, 16);
    kl_free(allocator, first, 16);
    return 0;
}
