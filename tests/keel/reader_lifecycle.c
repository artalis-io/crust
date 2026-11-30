/* Link against Keel's actual factory and allocator dispatch. */
#include <keel/http_body_reader.h>
#include <assert.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef struct {
    int fail_on, attempts, frees, resize_attempts, fail_resize;
    void *live[2];
    size_t sizes[2];
} Trace;

static void *allocate(void *ctx, size_t size) {
    Trace *t = ctx;
    int slot = t->attempts++;
    assert(slot < 2);
    if (t->attempts == t->fail_on) return NULL;
    t->sizes[slot] = size;
    t->live[slot] = malloc(size);
    assert(t->live[slot]);
    return t->live[slot];
}

static void *resize(void *ctx, void *ptr, size_t old, size_t size) {
    Trace *t = ctx;
    assert(ptr == t->live[1] && old == t->sizes[1] && size > old);
    ++t->resize_attempts;
    if (t->fail_resize) return NULL;
    /* Force relocation to exercise recovery through the updated child. */
    void *replacement = malloc(size);
    assert(replacement);
    memcpy(replacement, ptr, old);
    free(ptr);
    t->live[1] = replacement;
    t->sizes[1] = size;
    return replacement;
}

static void release(void *ctx, void *ptr, size_t size) {
    Trace *t = ctx;
    int expected = t->live[1] ? 1 : 0;
    assert(ptr && ptr == t->live[expected] && size == t->sizes[expected]);
    t->live[expected] = NULL;
    t->frees++;
    free(ptr);
}

int main(void) {
    for (int failure = 0; failure <= 2; ++failure) {
        Trace trace = {.fail_on = failure};
        KlAllocator allocator = {allocate, resize, release, &trace};
        KlHttpBodyReader *base = kl_http_body_reader_buffer(&allocator, NULL, NULL);
        if (failure == 0) {
            assert(base && trace.attempts == 2 && trace.frees == 0);
            KlHttpBufReader *reader = trace.live[0];
            assert(base == &reader->base && reader->data == trace.live[1]);
            assert(reader->alloc == &allocator && reader->cap == trace.sizes[1]);
            base->destroy(base);
            assert(trace.frees == 2);
        } else {
            assert(!base && trace.attempts == failure && trace.frees == failure - 1);
        }
        assert(!trace.live[0] && !trace.live[1]);
    }
    Trace trace = {0};
    KlAllocator allocator = {allocate, resize, release, &trace};
    KlHttpBodyReader *base = kl_http_body_reader_buffer(&allocator, NULL, (void *)(uintptr_t)1500);
    assert(base);
    char block[1024];
    memset(block, 'a', sizeof(block));
    assert(base->on_data(base, block, sizeof(block)) == 0);
    trace.fail_resize = 1;
    assert(base->on_data(base, "b", 1) == -1);
    KlHttpBufReader *reader = trace.live[0];
    assert(reader->len == 1024 && reader->data == trace.live[1] && reader->cap == 1024);
    trace.fail_resize = 0;
    assert(base->on_data(base, "b", 1) == 0);
    assert(reader->len == 1025 && reader->cap == 1500 && reader->data[1024] == 'b');
    assert(memcmp(reader->data, block, sizeof(block)) == 0);
    assert(base->on_data(base, block, sizeof(block)) == -1);
    assert(trace.resize_attempts == 2 && reader->len == 1025);
    base->destroy(base);
    assert(trace.frees == 2 && !trace.live[0] && !trace.live[1]);
    return 0;
}
