#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A fortified copy whose object-size query has type 1. Synthetic. */
int bc_chk_type1(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (len > br->cap - br->len)
        return -1;
    __builtin___memcpy_chk(br->data + br->len, data, len, __builtin_object_size(br->data + br->len, 1));
    br->len += len;
    return 0;
}
