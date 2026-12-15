#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: a condition mixing the receiver null test with a declared read (refused). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    if (c->req.reader && c->paused) {
        c->cut = 1;
        return 1;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
