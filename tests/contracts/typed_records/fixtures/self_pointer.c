#include "common.h"

/* A pointer into a tracked resource is not a representation constant. */
int self_pointer(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->next = e;
    e->count = 1;
    int c = e->count;
    free(e);
    return c;
}
