#include "common.h"

/* Only one member is ever initialized; the record is released partially built. */
int partial(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->count = 5;
    int c = e->count;
    free(e);
    return c;
}
