#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* The on_body shape over the synthetic path: the receiver reached from formal p through a void *
   member (explicitly designated as a Session), a request pointer, and the nullable reader; the actual
   null test selects the alternative. Synthetic; not production evidence. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    if (req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
