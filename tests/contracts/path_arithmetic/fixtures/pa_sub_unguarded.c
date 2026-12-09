#include "limited.h"

/* n - 1 with n possibly 0: wraps below zero. */
int pa_sub_unguarded(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t prev = len - 1;
    return 0;
}
