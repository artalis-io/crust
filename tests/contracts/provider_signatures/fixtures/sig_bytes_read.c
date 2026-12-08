#include "containers.h"

/* Defect: reads through the byte source (no accessible extent is established). */
int sig_bytes_read(struct vbase *self, const char *data, size_t len)
{
    (void)self;
    (void)len;
    return data[0];
}
