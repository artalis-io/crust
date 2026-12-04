#include "common.h"

int nullable_null(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->next = NULL;
    int linked = e->next != NULL;
    free(e);
    return linked;
}
