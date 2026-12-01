/* Empty public lifecycle against a deterministic, positive-size replacement ABI. */
#include "arraylist.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

static void *parent_base, *child_base;
static size_t child_bytes;
static unsigned attempts, releases;
enum outcome { PRESERVE_ON_FAILURE, REUSE_ADDRESS, MOVE_ADDRESS };
static enum outcome next;

void *fixture_malloc(size_t n)
{
    if (!parent_base) {
        assert(!child_base && n == sizeof(struct array_list));
        parent_base = malloc(n);
        assert(parent_base);
        return parent_base;
    }
    assert(!child_base && n <= 1024);
    child_base = malloc(1024);
    assert(child_base);
    child_bytes = n;
    return child_base;
}

void *fixture_realloc(void *old_base, size_t n)
{
    assert(old_base == child_base && n > 0 && n <= 1024);
    ++attempts;
    if (next == PRESERVE_ON_FAILURE)
        return NULL;
    if (next == MOVE_ADDRESS) {
        void *replacement = malloc(1024);
        assert(replacement);
        memcpy(replacement, child_base, n < child_bytes ? n : child_bytes);
        free(child_base);
        child_base = replacement;
    }
    child_bytes = n;
    return child_base;
}

void fixture_free(void *p)
{
    ++releases;
    if (child_base) {
        assert(child_base == p);
        child_base = NULL;
    } else {
        assert(parent_base && parent_base == p);
        parent_base = NULL;
    }
    free(p);
}

static void unexpected_element(void *element)
{
    (void)element;
    abort();
}

static void inventory(struct array_list *r, size_t slots)
{
    assert(parent_base == r && r->array == child_base);
    assert(r->length == 0 && r->size == slots && child_bytes == slots * sizeof(void *));
    assert(r->free_fn == unexpected_element);
}

int main(void)
{
    struct array_list *r = array_list_new2(unexpected_element, 2);
    inventory(r, 2);
    next = PRESERVE_ON_FAILURE;
    assert(array_list_shrink(r, 7) == -1);
    inventory(r, 2);
    next = REUSE_ADDRESS;
    assert(array_list_shrink(r, 7) == 0);
    inventory(r, 7);
    assert(array_list_shrink(r, 7) == 0 && attempts == 2);
    next = PRESERVE_ON_FAILURE;
    assert(array_list_shrink(r, 1) == -1);
    inventory(r, 7);
    next = MOVE_ADDRESS;
    assert(array_list_shrink(r, 0) == 0);
    inventory(r, 1);
    assert(array_list_shrink(r, (size_t)-1) == -1 && attempts == 4);
    array_list_free(r);
    assert(!child_base && !parent_base && releases == 2);
    return 0;
}
