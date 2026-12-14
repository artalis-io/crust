#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* The slot of one record called with another record as its receiver: refused. Synthetic. */
int forward(struct vbase *self, struct vbase *other, const char *data, size_t len)
{
    if (self->feed(other, data, len) < 0)
        return -1;
    return 0;
}
