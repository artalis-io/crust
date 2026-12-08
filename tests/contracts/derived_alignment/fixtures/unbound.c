#include "pool.h"
#include "records.h"

/* The same function without the library header: the configuration header is not
 * a dependency of the unit. Synthetic; not evidence. */
int unbound(PoolAllocator *pool)
{
    struct node *n = pool_alloc(pool, sizeof(struct node));
    if (!n)
        return 0;
    n->next = NULL;
    n->label = node_label;
    n->weight = 5;
    n->id = 3;
    int v = n->id;
    pool_free(pool, n, sizeof(struct node));
    return v;
}
