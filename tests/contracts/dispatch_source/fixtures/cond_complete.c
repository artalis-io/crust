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

/* S1-C: the shape of Keel's kl_http_request_body_complete. With no connection (alternative A: r->ctx == NULL),
   the request's own reader is fed if present; with one (alternative B), mark_owed's summary is applied to it (M1).
   Synthetic. */
int xreq_complete(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}
