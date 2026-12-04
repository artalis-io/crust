#include "common.h"

int uninitialized_pointer(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->count = 1;
    int linked = e->next != NULL;
    free(e);
    return linked;
}
