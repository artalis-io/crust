#include "pool.h"
#include "records.h"

int pool_siblings(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->second = 9;
    t->first = 7;
    int s = t->second;
    pool_free(pool, t, sizeof(struct twin));
    return s;
}
