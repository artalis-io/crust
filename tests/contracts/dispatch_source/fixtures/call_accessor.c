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

/* S1-B: the caller reaches the connection through the bound accessor xreq_conn (path level 1) and applies
   mark_owed's summary there, its result discarded. Synthetic. */
void xreq_mark_acc(XReq *r)
{
    SConn *c = xreq_conn(r);
    (void)mark_owed(c);
}
