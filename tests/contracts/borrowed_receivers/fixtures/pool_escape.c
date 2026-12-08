#include "containers.h"

struct vbase *pool_kept;

/* Defect: the lent receiver escapes into a global. */
void pool_escape(struct vbase *self)
{
    pool_kept = self;
}
