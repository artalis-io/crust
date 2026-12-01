#include "profile.h"
#include "curl_setup.h"
#include "dynbuf.h"
#include <assert.h>
#include <stdlib.h>
#include <string.h>

/* Instrument only the upstream translation unit's allocator calls. */
static char *allocated;
static size_t allocated_size;
static unsigned attempts, releases;
static int force_failure, reuse_address;

static void *test_resize(void *old, size_t size)
{
    assert(old == allocated && size <= 128 && size > 0);
    ++attempts;
    if (force_failure && old) return NULL;
    if (old && reuse_address) {
        allocated_size = size;
        return old;
    }
    char *fresh = malloc(128);
    assert(fresh);
    if (old) {
        memcpy(fresh, old, size < allocated_size ? size : allocated_size);
        free(old);
    }
    allocated = fresh;
    allocated_size = size;
    return fresh;
}

static void test_free(void *p)
{
    if (!p) return;
    assert(p == allocated);
    ++releases;
    allocated = NULL;
    allocated_size = 0;
    free(p);
}

#define realloc test_resize
#define free test_free
#include "dynbuf.c"
#undef free
#undef realloc

void consume(struct dynbuf *owner);

int main(void)
{
    char initial[30];
    memset(initial, 'x', sizeof(initial));
    for (force_failure = 0; force_failure < 2; ++force_failure) {
        for (reuse_address = 0; reuse_address < 2; ++reuse_address) {
            struct dynbuf owner;
            attempts = releases = 0;
            Curl_dyn_init(&owner, 128);
            assert(Curl_dyn_addn(&owner, initial, sizeof(initial)) == CURLE_OK);
            {
                const char *before = Curl_dyn_ptr(&owner);
                assert(before && before[0] == 'x');
            }
            CURLcode rc = Curl_dyn_addn(&owner, "0123456789", 10);
            assert(attempts == 2);
            if (force_failure) {
                assert(rc == CURLE_OUT_OF_MEMORY && releases == 1);
                assert(!Curl_dyn_ptr(&owner) && Curl_dyn_len(&owner) == 0);
                assert(owner.allc == 0);
            } else {
                const char *fresh = Curl_dyn_ptr(&owner);
                assert(rc == CURLE_OK && Curl_dyn_len(&owner) == 40);
                assert(fresh && fresh[0] == 'x' && fresh[30] == '0' && fresh[40] == '\0');
            }
            Curl_dyn_free(&owner);
            assert(!allocated && releases == 1);

            struct dynbuf *heap_owner = malloc(sizeof(*heap_owner));
            assert(heap_owner);
            attempts = releases = 0;
            Curl_dyn_init(heap_owner, 128);
            assert(Curl_dyn_addn(heap_owner, initial, sizeof(initial)) == CURLE_OK);
            consume(heap_owner);
            assert(!allocated && attempts == 2 && releases == 1);
        }
    }
    return 0;
}
