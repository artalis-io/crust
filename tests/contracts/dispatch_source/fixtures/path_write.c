#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* An intermediate path object written during the call: not a stable read-only path (refused). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    req->seen = len;
    if (req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
