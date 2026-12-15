#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: the value formal also used as a condition (refused: only a write value). Synthetic. */
int conn_feed(Conn *c, const char *at, size_t len, int status)
{
    c->cut = 1;
    c->status = status;
    if (status) c->cut = 0;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
