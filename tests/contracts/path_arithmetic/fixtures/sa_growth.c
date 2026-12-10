#include <stdint.h>
#include "limited.h"

/* Keel cab77b02 buf_on_data lines 15-32, transcribed (the length guard, the limit and room tests, and
   the capacity growth), stopping before the reallocation. Synthetic; not production evidence. */
int sa_growth(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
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
        return 1;
    }
    return 0;
}
