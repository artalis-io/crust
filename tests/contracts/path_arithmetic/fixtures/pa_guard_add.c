#include <stdint.h>
#include "limited.h"

/* n + 1 only where n < SIZE_MAX. */
int pa_guard_add(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len < SIZE_MAX) {
        size_t next = len + 1;
        return 1;
    }
    return 0;
}
