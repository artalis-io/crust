#include "pool.h"
#include "records.h"

/* The same variable receives a second allocation, which is initialized again. */
int pool_reacquire(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    pool_free(pool, t, sizeof(struct twin));
    t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 4;
    int f = t->first;
    pool_free(pool, t, sizeof(struct twin));
    return f;
}
