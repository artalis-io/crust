#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"
#include <string.h>

/* Provider unit B: another internal-linkage definition with the same name as unit A's, refusing every
   chunk. A static name is scoped to its unit: binding A's pin to this unit must be refused. Synthetic. */
static int feed_impl(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    (void)len;
    return -1;
}

int (*const reader_feed)(struct vbase *, const char *, size_t) = feed_impl;
