#include "holders.h"

/* An opaque data pointer reinterpreted as a descriptor. */
int opaque_member(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->opaque = NULL;
    h->alloc = (PoolAllocator *)h->opaque;
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
