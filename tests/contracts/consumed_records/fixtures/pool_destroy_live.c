#include "containers.h"

/* A live (non-null) child premise: no null test. */
void pool_destroy_live(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
