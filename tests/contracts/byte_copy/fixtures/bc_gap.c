#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy at len + 1 (one uninitialized byte before it). Synthetic. */
int bc_gap(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (br->len >= br->cap)
        return -1;
    if (len > br->cap - br->len - 1)
        return -1;
    memcpy(br->data + (br->len + 1), data, len);
    return 0;
}
