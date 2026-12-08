#include "containers.h"

/* Releases the child and restores the invariant by nulling the member: the record is
   given back with a null child, which a nullable entry admits. */
void pool_clear_child(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    if (b->data) {
        pool_free(b->alloc, b->data, b->cap);
        b->data = NULL;
    }
}
