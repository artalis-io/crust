#include "limited.h"

/* n - 1 only where n > 0. */
int pa_guard_sub(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len > 0) {
        size_t prev = len - 1;
        return 1;
    }
    return 0;
}
