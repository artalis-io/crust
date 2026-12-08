#include "containers.h"

/* Defect for M2a: the size formal is compared (no comparison of a formal is admitted). */
int sig_size_used(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len)
        return 1;
    return 0;
}
