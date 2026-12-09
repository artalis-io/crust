#include "limited.h"

/* Storing another entry value into the extent member ends the child's extent relation. */
void es_cap_store(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    size_t n = b->len;
    b->cap = n;
}
