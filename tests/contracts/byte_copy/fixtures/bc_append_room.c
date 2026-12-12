#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy at len after the length and room tests, then len += n. Synthetic. */
int bc_append_room(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (len > br->cap - br->len)
        return -1;
    memcpy(br->data + br->len, data, len);
    br->len += len;
    return 0;
}
