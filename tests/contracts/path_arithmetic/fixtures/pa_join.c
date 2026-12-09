#include "limited.h"

/* A fact from one branch is used there, and not carried past the join. */
int pa_join(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len <= 10) {
        size_t small = len + 5;
    }
    size_t next = len + 5;
    return 0;
}
