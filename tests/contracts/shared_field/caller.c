#include "crust.h"
#include <stdlib.h>

struct counters {
    int accepted;
    int deferred;
};

int inspect(const struct counters *input);

/* Separate translation unit. All owned storage is acquired and released here. */
int main(void)
{
    if (inspect(NULL) != 0)
        return 1;

    struct counters *owner = malloc(sizeof *owner);
    if (!owner)
        return 0;
    owner->accepted = 19;
    owner->deferred = 11;

    const struct counters *first = owner;
    const struct counters *second = owner;
    int a = inspect(first);
    int b = inspect(second);
    CR_END(first);
    int c = inspect(second);
    CR_END(second);

    owner->accepted = 23;
    const struct counters *fresh = owner;
    int d = inspect(fresh);
    CR_END(fresh);
    free(owner);
    return a != 19 || b != 19 || c != 19 || d != 23;
}
