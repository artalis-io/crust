#include <keel/allocator.h>

/* Reject: the same descriptor storage designates another instance at release. */
int changed_context(KlAllocator *allocator, KlAllocator *other)
{
    KlAllocator copy = *allocator;
    void *first = kl_malloc(&copy, 16);
    if (!first)
        return 1;
    copy.ctx = other->ctx;
    kl_free(&copy, first, 16);
    return 0;
}
