#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* M1: a leaf callee (no dispatch or call of its own), verified as its own function: an E2 write and an imported
   read-only call over the access path c->req.reader. Synthetic. */
static int mark_owed(SConn *c)
{
    c->cut = 1;
    if (sconn_resumed(c))
        return 1;
    return 0;
}

/* M1 control: the direct call without the caller's null test of the path's value (the callee's root is premised
   non-null; on the caller's null alternative no record is live). Synthetic. */
int conn_mark(SConn *c)
{
    if (mark_owed(c) == 1)
        return 1;
    return 0;
}
