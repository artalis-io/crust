#include "holders.h"

/* Released through the sibling member, which designates the other instance. */
int wrong_member(PoolAllocator *first, PoolAllocator *second)
{
    struct holder *h = pool_alloc(first, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = first;
    h->backup = second;
    pool_free(h->backup, h, sizeof(struct holder));
    return 1;
}
