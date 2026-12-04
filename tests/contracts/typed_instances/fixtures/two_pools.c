#include "pool.h"
#include "records.h"

/* Two descriptors; the record is acquired and released through the first. */
int two_pools(PoolAllocator *pool, PoolAllocator *spare)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 2;
    int f = t->first;
    pool_free(pool, t, sizeof(struct twin));
    return f;
}
