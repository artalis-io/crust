#include "limited.h"

#define LENGTH(r) ((r)->len)

/* A member load spelled through a macro: its site stays refused (only operand-expression sites are
   given their expansion line). */
int pa_macro_load(struct vbase *self, const char *data, size_t len)
{
    LimitBuf *b = (LimitBuf *)self;
    (void)data;
    if (len > b->cap - LENGTH(b))
        return -1;
    return 0;
}
