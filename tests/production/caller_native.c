#include <assert.h>
#include <stdint.h>
#include <string.h>
#include <keel/http1_parser.h>
#include <keel/http_body_reader.h>

/* Drive the real llhttp -> on_body -> buffer reader call chain. */
int main(void) {
    static const char message[] = "POST / HTTP/1.1\r\nContent-Length: 3\r\n\r\nabc";
    for (unsigned mode = 0; mode < 3; ++mode) {
        KlAllocator alloc = kl_allocator_default();
        KlHttp1RequestParser *parser = kl_http1_request_parser_llhttp(&alloc);
        KlHttpRequest req = {0};
        size_t consumed = 0;
        assert(parser);
        assert(parser->parse(parser, &req, message, sizeof(message)-1, &consumed) ==
               KL_HTTP1_PARSE_HEADERS_OK);
        assert(consumed == sizeof(message)-4);
        if (mode) {
            req.body_reader = kl_http_body_reader_buffer(&alloc, &req,
                (void *)(uintptr_t)(mode == 1 ? 3 : 2));
            assert(req.body_reader);
        }
        KlHttp1ParseResult result = parser->parse(parser, &req, message + consumed, 3, &consumed);
        assert(result == (mode == 2 ? KL_HTTP1_PARSE_ERROR : KL_HTTP1_PARSE_OK));
        if (req.body_reader) {
            KlHttpBufReader *buffer = (KlHttpBufReader *)req.body_reader;
            assert(buffer->len == (mode == 1 ? 3UL : 0UL));
            if (mode == 1) assert(memcmp(buffer->data, "abc", 3) == 0);
            req.body_reader->destroy(req.body_reader);
        }
        parser->destroy(parser);
    }
    return 0;
}
