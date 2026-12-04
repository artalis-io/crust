#include "common.h"

int read_after_free(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->count = 1;
    free(e);
    int c = e->count;
    return c;
}
