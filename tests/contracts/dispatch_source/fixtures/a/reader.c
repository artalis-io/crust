#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"
#include <string.h>

/* Provider unit A: the feed slot's provider, an internal-linkage definition (the shape of Keel ee63966
   buf_on_data, transcribed over the synthetic bounded buffer). Synthetic; not production evidence. */
static int feed_impl(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (br->max_size > 0 && len > br->max_size - br->len)
        return -1;
    if (len > br->cap - br->len) {
        size_t need = br->len + len;
        size_t new_cap;
        if (br->cap > SIZE_MAX / 2)
            new_cap = need;
        else
            new_cap = br->cap * 2;
        if (new_cap < need)
            new_cap = need;
        if (br->max_size > 0 && new_cap > br->max_size)
            new_cap = br->max_size;
        char *new_data = pool_realloc(br->alloc, br->data, br->cap, new_cap);
        if (!new_data) return -1;
        br->data = new_data;
        br->cap = new_cap;
    }
    memcpy(br->data + br->len, data, len);
    br->len += len;
    return 0;
}

/* The unit's only use of the provider: its address, so the definition is referenced. */
int (*const reader_feed)(struct vbase *, const char *, size_t) = feed_impl;
