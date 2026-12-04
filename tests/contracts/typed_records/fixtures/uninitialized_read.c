#include "common.h"

int uninitialized_read(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->total = 1;
    int c = e->count;
    free(e);
    return c;
}
