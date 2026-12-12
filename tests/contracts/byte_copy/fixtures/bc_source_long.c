#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy of n + 1 bytes from a source of n bytes (the length test bounds n + 1). Synthetic. */
int bc_source_long(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len >= SIZE_MAX - br->len)
        return -1;
    if (len + 1 > br->cap - br->len)
        return -1;
    memcpy(br->data + br->len, data, len + 1);
    br->len += len + 1;
    return 0;
}
