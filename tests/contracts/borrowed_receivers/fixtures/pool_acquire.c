#include "containers.h"

/* Defect: acquires a local allocation and leaves it live at return. */
void pool_acquire(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    char *scratch = pool_alloc(b->alloc, 8);
}
