#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: a written value read from another member (refused: a literal or a value formal only). Synthetic. */
int conn_feed(Conn *c, const char *at, size_t len, int status)
{
    c->cut = c->status;
    c->status = status;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
