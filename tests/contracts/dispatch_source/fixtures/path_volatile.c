#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* A volatile path local: volatile accesses are outside the path (refused). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *volatile req = s->current;

    if (req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
