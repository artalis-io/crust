#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* The dispatch on the null alternative: the test inverted (rejected: no dispatch on a null receiver). */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;
    Request *req = s->current;

    if (!req->reader) {
        if (req->reader->feed(req->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
