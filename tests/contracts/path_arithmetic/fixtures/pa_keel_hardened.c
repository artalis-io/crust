#include <stdint.h>
#include "limited.h"

/* Keel cab77b02 buf_on_data lines 15-23 (the length guard, the limit test and the room test),
   transcribed; not production evidence. SIZE_MAX - br->len has type unsigned long here: size_t's
   canonical type on this target, spelled without the typedef. */
int pa_keel_hardened(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (len > SIZE_MAX - br->len)
        return -1;
    if (br->max_size > 0 && len > br->max_size - br->len)
        return -1;
    if (len > br->cap - br->len) {
        size_t need = br->len + len;
        return 1;
    }
    return 0;
}
