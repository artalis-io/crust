#include <assert.h>
#include <stdlib.h>
#include <string.h>

/* Overallocate the initial backing for the allocator's address-reuse path. */
static char *backing;
static void *root;
static unsigned attempts, failures, releases;
static int reuse;

static void *replace_bytes(void *old, size_t size)
{
    assert(old == backing && size > 8 && size <= 128);
    ++attempts;
    if (attempts <= failures) return NULL;
    if (reuse) return backing;
    char *fresh = malloc(size);
    assert(fresh);
    memcpy(fresh, backing, 8);
    free(backing);
    backing = fresh;
    return fresh;
}

static void release_bytes(void *p)
{
    if (releases == 0) assert(p == backing);
    else assert(releases == 1 && p == root);
    ++releases;
    free(p);
}

#define realloc replace_bytes
#define free release_bytes
#include "client.c"
#undef free
#undef realloc

int main(void)
{
    for (failures = 0; failures <= 2; ++failures) {
        for (reuse = 0; reuse <= 1; ++reuse) {
            kstring_t *owner = malloc(sizeof(*owner));
            assert(owner);
            backing = malloc(128);
            assert(backing);
            backing[0] = 'a';
            owner->s = backing;
            owner->l = 1;
            owner->m = 8;
            root = owner;
            releases = attempts = 0;
            consume_string(owner);
            assert(attempts == (failures ? 2u : 1u) && releases == 2);
        }
    }
    return 0;
}
