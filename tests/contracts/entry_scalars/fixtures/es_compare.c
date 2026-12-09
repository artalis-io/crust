#include "limited.h"

/* Comparisons belong to M2c. */
int es_compare(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    size_t n = b->len;
    size_t c = b->cap;
    if (n > c)
        return -1;
    return 0;
}
