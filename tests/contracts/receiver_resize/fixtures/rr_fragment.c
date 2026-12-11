#include <stdint.h>
#include "limited.h"
#include "pool_resize.h"

/* Keel ee63966 buf_on_data lines 15-37, transcribed: the length guard, the limit and room tests, the
   capacity growth, and the reallocation with its install and re-relation. It stops before the copy
   (lines 39-40), which stays outside M3. Synthetic; not production evidence. */
int rr_fragment(struct vbase *self, const char *data, size_t len)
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
        char *new_data = pool_realloc(br->alloc, br->data, br->cap, new_cap);
        if (!new_data) return -1;
        br->data = new_data;
        br->cap = new_cap;
    }
    return 0;
}
