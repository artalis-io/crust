#include "containers.h"

void missing_child(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
