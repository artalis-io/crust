/* Exercise the actual multipart source with exact-size releases and forced relocation. */
#include <keel/http_body_reader_multipart.h>
#include <assert.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    void *base;
    size_t extent;
} Block;

enum { MAX_LIVE = 6 };  /* parent, two backing buffers, three metadata strings */

typedef struct {
    Block blocks[MAX_LIVE];
    size_t fail_on;
    size_t attempts;
    size_t live;
    size_t replacements;
} Heap;

static Block *find_block(Heap *heap, void *base) {
    for (size_t i = 0; i < MAX_LIVE; ++i) {
        if (heap->blocks[i].base == base) return &heap->blocks[i];
    }
    assert(0 && "unknown allocation or live inventory overflow");
    abort();
}

static void *new_block(void *context, size_t extent) {
    Heap *heap = context;
    assert(extent > 0);
    if (++heap->attempts == heap->fail_on) return NULL;
    Block *slot = find_block(heap, NULL);
    slot->base = malloc(extent);
    assert(slot->base);
    slot->extent = extent;
    ++heap->live;
    return slot->base;
}

static void *replace_block(void *context, void *base, size_t old, size_t extent) {
    Heap *heap = context;
    if (!base) {
        assert(old == 0);
        return new_block(heap, extent);
    }
    Block *slot = find_block(heap, base);
    assert(slot->extent == old && extent > old);
    ++heap->replacements;
    if (++heap->attempts == heap->fail_on) return NULL;
    void *fresh = malloc(extent);
    assert(fresh);
    memcpy(fresh, base, old);
    free(base);
    *slot = (Block){fresh, extent};
    return fresh;
}

static void drop_block(void *context, void *base, size_t extent) {
    Heap *heap = context;
    assert(base);
    Block *slot = find_block(heap, base);
    assert(extent == slot->extent);
    if (slot == heap->blocks) assert(heap->live == 1);  /* parent released last */
    *slot = (Block){0};
    --heap->live;
    free(base);
}

static const char wire[] =
    "--q\r\n"
    "Content-Disposition: form-data; name=\"old\"; filename=\"retired\"\r\n"
    "Content-Type: first/type\r\n"
    "Content-Disposition: form-data; name=\"first\"; filename=\"\"\r\n"
    "Content-Type: second/type\r\n\r\n"
    "abc\r\n--q\r\n"
    "Content-Disposition: form-data; name=last\r\n\r\n"
    "xyz\r\n--q--\r\n";

static size_t run(size_t fail_on) {
    Heap heap = {.fail_on = fail_on};
    KlAllocator allocator = {new_block,replace_block,drop_block,&heap};
    KlHttpRequest request = {0};
    request.num_headers = 1;
    request.headers[0].name = "Content-Type";
    request.headers[0].name_len = 12;
    request.headers[0].value = "multipart/form-data; boundary=q";
    request.headers[0].value_len = strlen(request.headers[0].value);
    KlHttpMultipartConfig config = {.max_total_size = sizeof(wire)};
    KlHttpBodyReader *reader = kl_http_body_reader_multipart(&allocator,&request,&config);
    if (reader) {
        size_t offset = 0;
        size_t count = 0;
        unsigned parts = 0;
        int terminal = 0;
        /* Bound progress independently of the parser under test. */
        for (size_t steps = 0; !terminal && steps < 4 * sizeof(wire); ++steps) {
            KlHttpMultipartPartMeta meta;
            const char *data = NULL;
            size_t len = 0;
            switch (kl_http_multipart_next(reader,&meta,&data,&len)) {
            case KL_HTTP_MP_EVT_PART_BEGIN:
                ++parts;
                assert(parts <= 2);
                if (parts == 1) {
                    assert(meta.name_len == 5 && !strcmp(meta.name,"first"));
                    assert(meta.filename && meta.filename_len == 0 && !*meta.filename);
                    assert(meta.content_type_len == 11 && !strcmp(meta.content_type,"second/type"));
                } else {
                    assert(meta.name_len == 4 && !strcmp(meta.name,"last"));
                    assert(!meta.filename && meta.filename_len == 0);
                    assert(!meta.content_type && meta.content_type_len == 0);
                }
                break;
            case KL_HTTP_MP_EVT_PART_DATA:
                assert(data && len > 0 && count <= 6 && len <= 6 - count);
                assert(!memcmp(data,&"abcxyz"[count],len));
                count += len;
                break;
            case KL_HTTP_MP_EVT_NEED_DATA: {
                assert(offset < sizeof(wire)-1);
                size_t chunk = sizeof(wire)-1-offset;
                if (chunk > 11) chunk = 11;
                if (reader->on_data(reader,wire+offset,chunk) < 0) {
                    assert(fail_on > 0 && heap.attempts == fail_on);
                    terminal = 1;
                } else {
                    offset += chunk;
                    if (offset == sizeof(wire)-1) reader->on_complete(reader);
                }
                break;
            }
            case KL_HTTP_MP_EVT_PART_END:
                break;
            case KL_HTTP_MP_EVT_DONE:
                assert(!fail_on && parts == 2 && count == 6);
                terminal = 1;
                break;
            case KL_HTTP_MP_EVT_ERROR:
                assert(fail_on > 0 && heap.attempts == fail_on);
                terminal = 1;
                break;
            }
        }
        assert(terminal);
        reader->destroy(reader);
    } else {
        assert(fail_on == 1);
    }
    assert(!heap.live);
    for (size_t i = 0; i < MAX_LIVE; ++i) assert(!heap.blocks[i].base);
    if (!fail_on) assert(heap.replacements > 0);
    else assert(heap.attempts == fail_on);
    return heap.attempts;
}

int main(void) {
    const size_t attempts = run(0);
    for (size_t i = 1; i <= attempts; ++i) run(i);
    printf("multipart success and %zu allocator fault positions discharged all live blocks\n",attempts);
    return 0;
}
