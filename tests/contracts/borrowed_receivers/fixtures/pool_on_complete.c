#include "containers.h"

/* The shape of the production completion callback: the receiver is lent and discarded. */
void pool_on_complete(struct vbase *self)
{
    (void)self;
}
