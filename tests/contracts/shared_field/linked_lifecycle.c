#include <stddef.h>

extern void *malloc(size_t);
extern void free(void *);
struct auxiliary { int status; };
struct counters { int accepted; int deferred; };
int inspect(const struct counters *input);

int main(void)
{
    struct counters *owner = malloc(sizeof *owner);
    if (!owner)
        return 0;
    owner->accepted = 23;
    owner->deferred = 11;
    int result = inspect(owner);
    free(owner);
    return result;
}
