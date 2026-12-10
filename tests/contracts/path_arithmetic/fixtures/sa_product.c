#include "limited.h"

/* A product of two values: not linear, refused. */
int sa_product(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len < 100) {
        size_t square = len * len;
        return 1;
    }
    return 0;
}
