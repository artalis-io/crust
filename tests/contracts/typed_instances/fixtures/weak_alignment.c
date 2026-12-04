#include "pool.h"
#include "records.h"

/* Mixed members through a custom allocator, written last-declared first. */
int weak_alignment(PoolAllocator *pool)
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
