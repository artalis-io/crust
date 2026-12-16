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

/* M1 control: the callee through a function-pointer variable (not a direct call). Synthetic. */
int conn_mark(SConn *c)
{
    int (*mark)(SConn *) = mark_owed;
    if (c->req.reader) {
        if (mark(c) == 1)
            return 1;
    }
    return 0;
}
