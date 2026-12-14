#include "skewed.h"
#include "pool_resize.h"
#include <stddef.h>

/* The caller over the shared skewed header, without DS_SKEWED_LAYOUT. Synthetic. */
int forward(struct vbase *self, const char *data, size_t len)
{
    if (self->feed(self, data, len) < 0)
        return -1;
    return 0;
}
