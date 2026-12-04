#include "common.h"

int local_static(void)
{
    static const char here[] = "x";
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->name = here;
    e->count = 1;
    int c = e->count;
    free(e);
    return c;
}
