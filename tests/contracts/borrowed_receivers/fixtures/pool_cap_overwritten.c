#include "containers.h"

/* Defect: overwrites the extent member, ending the child's extent relation. */
void pool_cap_overwritten(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->cap = 16;
}
