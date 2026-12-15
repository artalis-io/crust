#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: a declared read used as a written value (refused). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    c->cut = c->paused;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
