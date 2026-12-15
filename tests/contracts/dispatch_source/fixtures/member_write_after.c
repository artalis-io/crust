#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: a declared write after the dispatch (accepted: the writes are disjoint from the path at every point). Synthetic. */
int conn_feed(Conn *c, const char *at, size_t len, int status)
{
    c->status = status;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    c->cut = 1;
    return 0;
}
