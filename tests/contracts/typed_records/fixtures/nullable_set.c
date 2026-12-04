#include "common.h"

int nullable_set(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->name = "literal";
    int named = e->name != NULL;
    free(e);
    return named;
}
