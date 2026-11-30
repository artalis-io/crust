#include <keel/http_body_reader.h>

#define BLOCK64 "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
#define BLOCK256 BLOCK64 BLOCK64 BLOCK64 BLOCK64
#define BLOCK1024 BLOCK256 BLOCK256 BLOCK256 BLOCK256

void feed_reader(KlAllocator *allocator, const KlHttpRequest *request, void *limit) {
    KlHttpBodyReader *reader = kl_http_body_reader_buffer(allocator, request, limit);
    if (!reader) return;
    reader->on_data(reader, BLOCK1024, 1024);
    reader->on_data(reader, "x", 1);
    reader->on_data(reader, "yz", 2);
    KlHttpBodyReader *last = _Generic((reader), default: (reader));
    const KlHttpBodyReader *view = last;
    (void)view;
    last->on_data(last, "z", 1);
    last->destroy(last);
}
