#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"
#include <string.h>

/* Provider unit D: a definition whose byte source is const unsigned char *: an admitted provider formal,
   but not the slot's canonical type (const char *). Synthetic. */
static int feed_impl(struct vbase *self, const unsigned char *data, size_t len)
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

int (*const reader_feed)(struct vbase *, const unsigned char *, size_t) = feed_impl;
