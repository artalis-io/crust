#include "containers.h"

/* Defect on one of two returns: the null-child path releases the lent record. */
void pool_one_return(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data)
        return;
    pool_free(b->alloc, b, sizeof(PoolBuf));
}
