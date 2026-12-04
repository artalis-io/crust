#include "holders.h"

int uninitialized(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->value = 1;
    pool_free(h->alloc, h, sizeof(struct holder));
    return 1;
}
