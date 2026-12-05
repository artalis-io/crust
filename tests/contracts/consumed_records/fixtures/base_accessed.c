#include "containers.h"

void base_accessed(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->base.destroy = 0;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
