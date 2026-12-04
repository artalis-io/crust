#include "pool.h"
#include "records.h"

/* Initialization of the first allocation is not inherited by the second. */
int stale_reacquire(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    pool_free(pool, t, sizeof(struct twin));
    t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    int f = t->first;
    pool_free(pool, t, sizeof(struct twin));
    return f;
}
