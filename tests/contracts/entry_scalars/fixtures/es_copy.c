#include "limited.h"

/* An exclusive receiver stores one entry value into another member. */
void es_copy(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    size_t c = b->cap;
    b->max_size = c;
}
