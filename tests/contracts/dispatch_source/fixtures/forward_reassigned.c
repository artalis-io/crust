#include "limited.h"
#include "pool_resize.h"
#include <stddef.h>

/* The receiver formal reassigned before the call: not stable, refused. Synthetic. */
int forward(struct vbase *self, const char *data, size_t len)
{
    self = self + 0;
    if (self->feed(self, data, len) < 0)
        return -1;
    return 0;
}
