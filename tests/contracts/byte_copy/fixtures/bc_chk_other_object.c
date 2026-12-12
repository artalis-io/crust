#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A fortified copy whose object-size query names another expression. Synthetic. */
int bc_chk_other_object(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (len > br->cap - br->len)
        return -1;
    __builtin___memcpy_chk(br->data + br->len, data, len, __builtin_object_size(br->data, 0));
    br->len += len;
    return 0;
}
