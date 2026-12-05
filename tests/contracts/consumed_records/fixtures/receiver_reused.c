#include "containers.h"

void receiver_reused(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    self->destroy = 0;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
