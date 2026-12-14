#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

void observe(Request **where);

/* A path local's address escapes: not a non-escaping local (refused). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    observe(&req);
    if (req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
