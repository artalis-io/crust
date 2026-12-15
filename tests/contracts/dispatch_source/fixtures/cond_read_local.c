#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: a declared read stored in a local (refused). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    int paused = c->paused;
    if (paused) {
        c->cut = 1;
        return 1;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
