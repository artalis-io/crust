#include <keel/allocator.h>

/* Reject: the release size differs from the captured extent. */
int wrong_size(KlAllocator *allocator)
{
    void *first = kl_malloc(allocator, 16);
    if (!first)
        return 1;
    kl_free(allocator, first, 32);
    return 0;
}
