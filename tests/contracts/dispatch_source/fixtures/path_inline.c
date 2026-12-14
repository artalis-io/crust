#include "pathway.h"
#include "pool_resize.h"
#include <stddef.h>

/* The path read in full at each use, through one path local for the void * conversion only (accepted:
   every read is of the same storage with no write between them). Synthetic. */
int path_forward(Parser *p, const char *at, size_t len)
{
    Session *s = p->data;

    if (s->current->reader) {
        if (s->current->reader->feed(s->current->reader, at, len) < 0)
            return -1;
    }
    return 0;
}
