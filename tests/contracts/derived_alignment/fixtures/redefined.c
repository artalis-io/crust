#include <lib/allocator.h>
#include "pool.h"
#include "records.h"
#undef LIB_ALLOC_ALIGNMENT
#define LIB_ALLOC_ALIGNMENT 16

/* The unit redefines the constant after the library header: its own macro table
 * and the header disagree. Synthetic; not evidence. */
int redefined(PoolAllocator *pool)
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
