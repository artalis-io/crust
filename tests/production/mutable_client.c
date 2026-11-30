#include <keel/http_body_reader.h>

void feed_reader(KlAllocator *allocator, const KlHttpRequest *request, void *limit) {
    if (!(size_t)limit) return;
    KlHttpBodyReader *reader = kl_http_body_reader_buffer(allocator, request, limit);
    if (!reader) return;
    reader->on_data(reader, "x", 1);
    reader->on_data(reader, "yz", 2);
    reader->destroy(reader);
}
