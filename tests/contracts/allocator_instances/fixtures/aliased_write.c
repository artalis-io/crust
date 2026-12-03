#include <keel/allocator.h>

extern void *spare_context;

/* Reject: a and b may name one descriptor object; writing through a can
 * change the instance that b designates. */
int aliased_write(KlAllocator *a, KlAllocator *b)
{
    void *first = kl_malloc(b, 16);
    if (!first)
        return 1;
    a->ctx = spare_context;
    kl_free(b, first, 16);
    return 0;
}
