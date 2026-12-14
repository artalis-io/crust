#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* A path local reassigned between the null test and the dispatch: the two reads of req->reader are
   structurally equal but need not read the same storage (refused). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    if (req->reader) {
        req = s->current + 0;
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
