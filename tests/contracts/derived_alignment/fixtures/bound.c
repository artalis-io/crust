#include <lib/allocator.h>
#include "pool.h"
#include "records.h"

/* A typed record (8-byte alignment) through an allocator whose alignment is the
 * library's configured constant. Synthetic; not evidence. */
int bound(PoolAllocator *pool)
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
