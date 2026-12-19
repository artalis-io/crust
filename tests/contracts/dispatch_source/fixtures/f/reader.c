#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"
#include <string.h>

/* Provider unit F (M1.2 qualification): the feed slot's provider appending only within the room it has (no
   reallocation): its returns change len and preserve the owned child. Synthetic; not production evidence. */
static int feed_impl(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (br->max_size > 0 && len > br->max_size - br->len)
        return -1;
    if (len > br->cap - br->len)
        return -1;
    memcpy(br->data + br->len, data, len);
    br->len += len;
    return 0;
}

/* The unit's only use of the provider: its address, so the definition is referenced. */
int (*const reader_feed)(struct vbase *, const char *, size_t) = feed_impl;
