#include "containers.h"

void cap_overwritten(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->cap = 16;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
