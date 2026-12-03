#include <keel/allocator.h>

/* Accept: a whole-descriptor copy re-establishes the instance after a write. */
int recopied(KlAllocator *allocator, KlAllocator *other)
{
    KlAllocator copy = *allocator;
    copy.ctx = other->ctx;
    copy = *allocator;
    void *first = kl_malloc(&copy, 16);
    if (!first)
        return 1;
    kl_free(allocator, first, 16);
    return 0;
}
