#include "pool.h"
#include "records.h"

/* Released with the size of another record. */
int wrong_size(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    t->first = 1;
    int f = t->first;
    pool_free(pool, t, sizeof(struct node));
    return f;
}
