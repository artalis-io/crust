#include "containers.h"

/* Defect: reads a member that no entry premise establishes as initialized. */
void pool_len_read(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->len)
        return;
}
