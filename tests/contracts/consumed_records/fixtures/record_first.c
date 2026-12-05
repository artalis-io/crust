#include "containers.h"

void record_first(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_free(b->alloc, b, sizeof(PoolBuf));
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
}
