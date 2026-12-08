#include "containers.h"

/* A read through a shared receiver: the owned member's null test. */
void pool_peek(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        return;
}
