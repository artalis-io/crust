#include "containers.h"

/* Defect: clears the allocator designation of the lent record. */
void pool_descriptor_null(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->alloc = NULL;
}
