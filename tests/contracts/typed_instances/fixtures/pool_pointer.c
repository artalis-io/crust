#include "pool.h"
#include "records.h"

int pool_pointer(PoolAllocator *pool)
{
    struct node *n = pool_alloc(pool, sizeof(struct node));
    if (!n)
        return 0;
    n->label = "x";
    int named = n->label != NULL;
    pool_free(pool, n, sizeof(struct node));
    return named;
}
