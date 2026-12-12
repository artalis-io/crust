#include <stdint.h>
#include <string.h>
#include "limited.h"
#include "pool_resize.h"

/* A copy at len with no test (len + n may wrap). Synthetic. */
int bc_unguarded(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    memcpy(br->data + br->len, data, len);
    return 0;
}
