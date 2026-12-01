#include <assert.h>
#include <stdlib.h>
#include <string.h>

static int fail_at, same_address, attempts, live, retirements;
static void *root;
static char *child;

static void *allocate_root(size_t bytes)
{
    assert(live == 0);
    if (++attempts == fail_at) return NULL;
    root = malloc(bytes);
    assert(root);
    ++live;
    return root;
}

static void *replace_child(void *p, size_t bytes)
{
    assert(p == child && bytes > 0 && bytes <= 64);
    if (++attempts == fail_at) return NULL;
    if (!p) {
        /* Reserve physical space so a later successful replacement can reuse its address. */
        child = malloc(64);
        assert(child);
        ++live;
    } else {
        ++retirements;
        if (!same_address) {
            char *fresh = malloc(64);
            assert(fresh);
            /* kputc initialized the first byte and its terminator. */
            memcpy(fresh, child, 2);
            free(child);
            child = fresh;
        }
    }
    return child;
}

static void release(void *p)
{
    if (!p) return;
    if (p == child) {
        child = NULL;
    } else {
        assert(p == root && !child);
        root = NULL;
    }
    --live;
    free(p);
}

#define malloc allocate_root
#define realloc replace_child
#define free release
#include "client.c"
#undef free
#undef realloc
#undef malloc

int main(void)
{
    for (same_address = 0; same_address <= 1; ++same_address) {
        for (fail_at = 0; fail_at <= 3; ++fail_at) {
            attempts = retirements = 0;
            assert(run_constructed() == fail_at);
            assert(!live && !root && !child);
            assert(attempts == (fail_at ? fail_at : 3));
            assert(retirements == (fail_at == 0));
        }
    }
}
