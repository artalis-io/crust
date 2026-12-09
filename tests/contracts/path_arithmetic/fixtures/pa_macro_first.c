#include <stdint.h>
#include "limited.h"

/* A comparison whose first token comes from a macro: its site is the expansion line. */
int pa_macro_first(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *br = (LimitBuf *)self;
    (void)data;
    if (SIZE_MAX - br->len < len)
        return -1;
    return 0;
}
