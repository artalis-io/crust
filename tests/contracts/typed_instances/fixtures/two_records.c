#include "pool.h"
#include "records.h"

int two_records(PoolAllocator *pool)
{
    struct twin *t = pool_alloc(pool, sizeof(struct twin));
    if (!t)
        return 0;
    struct node *n = pool_alloc(pool, sizeof(struct node));
    if (!n) {
        pool_free(pool, t, sizeof(struct twin));
        return 0;
    }
    t->first = 1;
    n->id = 2;
    pool_free(pool, n, sizeof(struct node));
    pool_free(pool, t, sizeof(struct twin));
    return 1;
}
