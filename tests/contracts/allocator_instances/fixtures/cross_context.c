#include <keel/allocator.h>

/* Reject: identical callbacks, different contexts are different instances. */
int cross_context(KlAllocator *a, KlAllocator *b)
{
    void *first = kl_malloc(a, 16);
    if (!first)
        return 1;
    kl_free(b, first, 16);
    return 0;
}
