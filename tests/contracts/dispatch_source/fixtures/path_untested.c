#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* A nullable receiver dispatched without its null test: the null alternative would dispatch (rejected). */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    if (req->reader->feed(req->reader, at, len) < 0)
        return -1;
    return 0;
}
