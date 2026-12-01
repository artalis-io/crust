/* Native normal-return evidence for the pinned factory and real empty-list destructor. */
#include "arraylist.h"
#include <assert.h>
#include <stdlib.h>

static struct {
    void *base;
    size_t extent;
} allocated[2];
static int calls;
static int failure;
static int releases;

void *fixture_malloc(size_t n)
{
    assert(calls < 2);
    int slot = calls++;
    allocated[slot].extent = n;
    if (slot == failure)
        return NULL;
    /* A successful zero-byte request has distinct, releasable backing. */
    void *base = malloc(n ? n : 1);
    assert(base);
    allocated[slot].base = base;
    return base;
}

void fixture_free(void *p)
{
    int slot = calls == 2 && allocated[1].base ? 1 : 0;
    assert(p && allocated[slot].base == p);
    allocated[slot].base = NULL;
    ++releases;
    free(p);
}

static void empty_element(void *p)
{
    (void)p;
    abort();
}

int main(void)
{
    const int counts[] = {-1, 0, 7};
    for (size_t n = 0; n < sizeof counts / sizeof counts[0]; ++n) {
        for (failure = -1; failure < 2; ++failure) {
            calls = releases = 0;
            struct array_list *r = array_list_new2(empty_element, counts[n]);
            if (counts[n] < 0) {
                assert(!r && calls == 0 && releases == 0);
            } else if (failure == 0) {
                assert(!r && calls == 1 && releases == 0);
            } else if (failure == 1) {
                assert(!r && calls == 2 && releases == 1);
            } else {
                assert(r && r == allocated[0].base && r->array == allocated[1].base);
                assert(r->size == (size_t)counts[n] && r->length == 0 && r->free_fn == empty_element);
                assert(allocated[0].extent == sizeof *r && allocated[1].extent == r->size * sizeof(void *));
                array_list_free(r);
                assert(calls == 2 && releases == 2);
            }
            assert(!allocated[0].base && !allocated[1].base);
        }
    }
    return 0;
}
