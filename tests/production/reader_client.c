#include <keel/http_body_reader.h>

void consume_reader(KlAllocator *allocator, const KlHttpRequest *request, void *limit) {
    KlHttpBodyReader *reader = kl_http_body_reader_buffer(allocator, request, limit);
    if (!reader) return;
    KlHttpBodyReader *last = _Generic((reader), default: (reader));
    {
        const KlHttpBodyReader *view = last;
        (void)view;
    }
    last->destroy(last);
}
