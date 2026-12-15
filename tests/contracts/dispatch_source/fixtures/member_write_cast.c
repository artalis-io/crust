#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: a declared member written through a cast of the path object (refused). Synthetic. */
int conn_feed(Conn *c, const char *at, size_t len, int status)
{
    ((Conn *)(void *)c)->cut = 1;
    c->status = status;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
