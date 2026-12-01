#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

void run(void);

static unsigned calls;
static unsigned failure;
static unsigned live;
static void *owners[2];

void *allocate_bytes(size_t size)
{
    assert(calls < 2);
    ++calls;
    if (calls == failure)
        return NULL;
    void *result = malloc(size);
    assert(result);
    owners[live++] = result;
    return result;
}

void release_bytes(void *owner)
{
    assert(live && owner == owners[live - 1]);
    owners[--live] = NULL;
    free(owner);
}

int main(void)
{
    for (failure = 0; failure <= 2; ++failure) {
        calls = 0;
        run();
        assert(live == 0);
        assert(calls == (failure == 1 ? 1u : 2u));
    }
    return 0;
}
