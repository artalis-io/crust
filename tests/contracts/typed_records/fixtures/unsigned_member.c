#include "common.h"

int unsigned_member(void)
{
    struct flags *f = malloc(sizeof(struct flags));
    if (!f)
        return 0;
    f->mask = 12;
    f->value = 4;
    int v = f->value;
    free(f);
    return v;
}
