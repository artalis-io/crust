#include <assert.h>
#include <stddef.h>
#include <stdlib.h>

#include "curl_setup.h"
#include <curl/curl.h>
#include "strdup.h"

/* Link the separate, unmodified strdup.c against controllable allocator callbacks. */
static void *live;
static int reject_request, calls, free_calls, nonnull_frees;

static void *resize(void *old, size_t bytes)
{
    assert(old == live && bytes == 16);
    ++calls;
    if (reject_request)
        return NULL;
    void *result = realloc(old, bytes);
    assert(result);
    live = result;
    return result;
}

static void release(void *old)
{
    ++free_calls;
    assert(old == live);
    if (old)
        ++nonnull_frees;
    free(old);
    live = NULL;
}

curl_malloc_callback Curl_cmalloc = malloc;
curl_realloc_callback Curl_crealloc = resize;
curl_free_callback Curl_cfree = release;

int main(void)
{
    for (int existing = 0; existing <= 1; ++existing) {
        for (reject_request = 0; reject_request <= 1; ++reject_request) {
            calls = free_calls = nonnull_frees = 0;
            live = existing ? malloc(8) : NULL;
            assert(!existing || live);
            if (existing)
                *(unsigned char *)live = 99;
            void *result = Curl_saferealloc(live, 16);
            assert(calls == 1 && free_calls == reject_request);
            assert(nonnull_frees == (existing && reject_request));
            assert(live == result);
            if (reject_request) {
                assert(!result);
            } else {
                assert(result);
                if (existing)
                    assert(*(unsigned char *)result == 99);
                release(result);
            }
            assert(!live);
        }
    }
}
