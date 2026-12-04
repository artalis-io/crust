#include "common.h"

/* A pointer member and an integer member are each overwritten. */
int overwrite(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->name = "first";
    e->count = 1;
    e->name = NULL;
    e->count = 3;
    int named = e->name != NULL;
    int c = e->count;
    free(e);
    return c != named;
}
