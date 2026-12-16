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

/* M1: the caller applies mark_owed's qualified summary at the direct call (its result tested), under its own null
   test of the path's value. One application per path: a later scalar application after a class that keeps the
   members unchanged would claim symbols the record no longer holds (the lowering's existing symbol tracking).
   Synthetic. */
int conn_mark(SConn *c)
{
    if (c->req.reader) {
        if (mark_owed(c) == 1)
            return 1;
    }
    return 0;
}
