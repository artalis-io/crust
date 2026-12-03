#include <keel/allocator.h>

/* Reject: the second allocation is released through the first instance. */
int wrong_instance(KlAllocator *a, KlAllocator *b)
{
    void *first = kl_malloc(a, 16);
    if (!first)
        return 1;
    void *second = kl_malloc(b, 32);
    if (!second) {
        kl_free(a, first, 16);
        return 2;
    }
    kl_free(a, second, 32);
    kl_free(a, first, 16);
    return 0;
}
