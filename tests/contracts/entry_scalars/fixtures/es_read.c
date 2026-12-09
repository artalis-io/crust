#include "limited.h"

/* A shared receiver reads its entry values into scalar locals. */
void es_read(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    size_t n = b->len;
    size_t c = b->cap;
    size_t m = b->max_size;
}
