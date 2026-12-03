#include <keel/allocator.h>

/* The allocator may fail either acquisition. Its context remains live
 * throughout this invocation. */
int acquire_pair(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    KlAllocator copy = *allocator;
    void *second = kl_malloc(&copy, 32);
    if (!second) {
        kl_free(&copy, first, 16);
        return 2;
    }
    kl_free(allocator, second, 32);
    kl_free(&copy, first, 16);
    return 0;
}
