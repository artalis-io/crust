#include "limited.h"

/* After a store, the member no longer holds its entry symbol: a load naming it is refused. */
void es_stale_load(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    b->len = 0;
    size_t n = b->len;
    b->max_size = n;
}
