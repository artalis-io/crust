#include "containers.h"

void foreign_base(struct vbase *self)
{
    Foreign *b = (Foreign *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(Foreign));
}
