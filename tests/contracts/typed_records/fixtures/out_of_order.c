#include "common.h"

/* Members written last-declared first, skipping interior padding. */
int out_of_order(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->next = NULL;
    e->name = entry_label;
    e->total = 40;
    e->count = 2;
    int c = e->count;
    free(e);
    return c;
}
