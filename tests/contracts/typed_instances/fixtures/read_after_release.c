#include "pool.h"
#include "records.h"

int read_after_release(PoolAllocator *pool)
{
    struct node *n = pool_alloc(pool, sizeof(struct node));
    if (!n)
        return 0;
    n->id = 1;
    pool_free(pool, n, sizeof(struct node));
    int v = n->id;
    return v;
}
