#include "containers.h"

/* Defect for M2a: the result is not an integer literal. */
int sig_nonliteral(struct vbase *self, const char *data, size_t len)
{
    int status = 0;
    (void)self;
    (void)data;
    (void)len;
    return status;
}
