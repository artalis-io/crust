#include "holders.h"

int zero_member(PoolAllocator *pool)
{
    struct holder *h = pool_alloc(pool, sizeof(struct holder));
    if (!h)
        return 0;
    h->alloc = 0;
    pool_free(pool, h, sizeof(struct holder));
    return 1;
}
