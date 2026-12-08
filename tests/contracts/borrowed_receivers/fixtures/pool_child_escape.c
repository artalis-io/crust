#include "containers.h"

char *pool_kept_data;

/* Defect: the lent record's owned child escapes into a global. */
void pool_child_escape(struct vbase *self)
{
    PoolBuf *b = (PoolBuf *)self;
    pool_kept_data = b->data;
}
