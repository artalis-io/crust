#include "limited.h"

/* n + 1 with no bound on n: wraps at SIZE_MAX. */
int pa_add_unguarded(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    size_t next = len + 1;
    return 0;
}
