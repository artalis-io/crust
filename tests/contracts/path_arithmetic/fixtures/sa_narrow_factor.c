#include "limited.h"

/* A factor converted from unsigned int at run time is a value, not a constant: refused. */
int sa_narrow_factor(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len < 100) {
        size_t scaled = len * b->small;
        return 1;
    }
    return 0;
}
