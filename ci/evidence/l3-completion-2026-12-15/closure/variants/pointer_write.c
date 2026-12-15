#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* E2: two declared member writes of the path object (a literal and the value formal), then the dispatch through the embedded request (accepted). Synthetic. */
int conn_feed(Conn *c, const char *at, size_t len, int status)
{
    { int *p = &c->cut; *p = 1; }
    c->status = status;
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
