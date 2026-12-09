#include <stdint.h>
#include "limited.h"

/* The hardened guard off by one (SIZE_MAX - br->len + 1 would itself wrap): refused. */
int pa_keel_hardened_off_by_one(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len + 1)
        return -1;
    if (len > br->cap - br->len) {
        size_t need = br->len + len;
        return 1;
    }
    return 0;
}
