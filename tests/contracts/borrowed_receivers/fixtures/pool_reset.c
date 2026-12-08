#include "containers.h"

/* An authorized mutation through an exclusive receiver: a member no premise relates. */
void pool_reset(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->len = 0;
}
