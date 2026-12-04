#include "pool.h"
#include "records.h"

int uninitialized_read(PoolAllocator *pool)
{
    struct node *n = pool_alloc(pool, sizeof(struct node));
    if (!n)
        return 0;
    n->weight = 1;
    int v = n->id;
    pool_free(pool, n, sizeof(struct node));
    return v;
}
