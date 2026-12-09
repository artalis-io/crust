#include "limited.h"

/* A load of a member that is not a declared entry scalar. */
void es_undeclared_load(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    size_t m = b->max_size;
}
