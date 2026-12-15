#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: a member of a packed record written (refused). Synthetic. */
int conn_feed(PConn *c, const char *at, size_t len)
{
    c->cut = 1;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
