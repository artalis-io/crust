#include "common.h"

/* Same-typed siblings keep distinct values. */
int siblings(void)
{
    struct twin *t = malloc(sizeof(struct twin));
    if (!t)
        return 0;
    t->second = 9;
    t->first = 7;
    t->tag = NULL;
    int s = t->second;
    free(t);
    return s;
}
