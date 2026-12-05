#include "containers.h"

/* Correct only under a live-child premise; the contract allows null. */
void unguarded_null(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
