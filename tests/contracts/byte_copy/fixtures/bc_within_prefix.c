#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy over the initialized prefix (offset 0, n <= len), len unchanged. Synthetic. */
int bc_within_prefix(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    if (len > br->len)
        return -1;
    size_t start = 0;
    memcpy(br->data + start, data, len);
    return 0;
}
