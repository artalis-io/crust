#include "limited.h"

/* unsigned long long has size_t's width on LP64 but is a distinct type: refused. */
int pa_wide_type(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > 18446744073709551615ULL - b->len)
        return -1;
    return 0;
}
