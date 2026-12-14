#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* The void * member converted by an explicit cast: casts are outside the access path (refused). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = (Session *)p->data;
    Request *req = s->current;

    if (req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
