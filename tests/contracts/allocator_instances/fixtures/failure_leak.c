#include <keel/allocator.h>

/* Reject: failure of the second acquisition leaks the first. */
int failure_leak(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    void *second = kl_malloc(allocator, 32);
    if (!second)
        return 2;
    kl_free(allocator, second, 32);
    kl_free(allocator, first, 16);
    return 0;
}
