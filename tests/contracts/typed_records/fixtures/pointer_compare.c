#include "common.h"

/* Only `member != NULL` is admitted; other pointer comparisons are not. */
int pointer_compare(void)
{
    struct entry *e = malloc(sizeof(struct entry));
    if (!e)
        return 0;
    e->name = entry_label;
    int same = e->name == entry_label;
    free(e);
    return same;
}
