#include <keel/allocator.h>

/* Reject: release evidence is bound to the other acquisition result. */
int result_binding(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    void *second = kl_malloc(allocator, 32);
    if (!second) {
        kl_free(allocator, first, 16);
        return 2;
    }
    kl_free(allocator, first, 32);
    kl_free(allocator, second, 16);
    return 0;
}
