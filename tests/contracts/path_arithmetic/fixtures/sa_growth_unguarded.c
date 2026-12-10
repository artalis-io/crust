#include <stdint.h>
#include "limited.h"

/* The same growth at e987b54d (no length guard): the unlimited-mode addition is refused first. */
int sa_growth_unguarded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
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
        return 1;
    }
    return 0;
}
