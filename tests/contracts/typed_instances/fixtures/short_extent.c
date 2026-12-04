#include "pool.h"
#include "records.h"

/* The allocation is smaller than the record it is used as. */
int short_extent(PoolAllocator *pool)
{
    struct node *n = pool_alloc(pool, 8);
    if (!n)
        return 0;
    n->id = 1;
    int v = n->id;
    pool_free(pool, n, 8);
    return v;
}
