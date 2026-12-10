#include "limited.h"

/* Multiplication by a constant under a bound: admitted since M2d. */
int pa_multiply(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)data;
    if (len < 100) {
        size_t twice = len * 2;
        return 1;
    }
    return 0;
}
