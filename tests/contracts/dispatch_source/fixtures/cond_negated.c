#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* S2: a negated conjunction with an enumerator inequality (accepted). Synthetic. */
int conn_cond(SConn *c, const char *at, size_t len)
{
    if (!(c->paused == 0 && c->state != ST_CLOSED)) {
        c->cut = 1;
        return 1;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}
