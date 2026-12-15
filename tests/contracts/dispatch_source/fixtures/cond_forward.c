#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: an unmodelled condition over two declared reads and an imported call; the owed write; then the dispatch (accepted). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    if (c->paused || c->state == ST_SUSPENDED || c->state == ST_CLOSED || sconn_resumed(c)) {
        c->cut = 1;
        return 1;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
