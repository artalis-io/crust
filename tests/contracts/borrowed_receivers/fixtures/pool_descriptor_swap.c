#include "containers.h"

static PoolAllocator pool_other = {7};

/* Defect: substitutes the allocator designation of the lent record. */
void pool_descriptor_swap(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    b->alloc = &pool_other;
}
