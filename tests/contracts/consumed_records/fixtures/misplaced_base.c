#include "containers.h"

void misplaced_base(struct vbase *self)
{
    Misplaced *b = (Misplaced *)self;
    if (b->data)
        pool_free(b->alloc, b->data, b->cap);
    pool_free(b->alloc, b, sizeof(Misplaced));
}
