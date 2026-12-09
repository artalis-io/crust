#include "limited.h"

/* A literal store rebinds a member: its entry symbol (and every relation naming it) no longer
   describes it. */
void es_reset(struct vbase *self)
{
    LimitBuf *b = (LimitBuf *)self;
    b->len = 0;
}
