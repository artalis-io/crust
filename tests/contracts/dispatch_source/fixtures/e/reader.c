#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"
#include <string.h>

/* Provider unit E: grows len without room (len <= cap fails at return): not verified in its
   own unit, so no caller may bind it. Synthetic. */
static int feed_impl(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len)
        return -1;
    br->len += len;
    return 0;
}

int (*const reader_feed)(struct vbase *, const char *, size_t) = feed_impl;
