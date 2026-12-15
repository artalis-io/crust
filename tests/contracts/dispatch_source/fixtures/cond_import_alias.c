#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: an imported call with an alias of the path object (refused). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    SConn *d = c;
    if (sconn_resumed(d)) {
        c->cut = 1;
        return 1;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
