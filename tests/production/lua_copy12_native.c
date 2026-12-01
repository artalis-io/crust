#include <assert.h>
#include <stdio.h>
#include <string.h>
#include <keel/http_body_reader_multipart.h>
#include "lua.h"
#include "lauxlib.h"

/* Drive the public pull interface, then read the Lua copy after destruction. */
static void exercise(lua_State *vm, const char *payload, int pre_intern) {
    const char type[] = "multipart/form-data; boundary=x";
    char wire[512];
    int count = snprintf(wire, sizeof wire,
        "--x\r\nContent-Disposition: form-data; name=\"a\"\r\n\r\n%s\r\n--x--\r\n", payload);
    assert(count > 0 && (size_t)count < sizeof wire);
    KlHttpRequest req = {0};
    req.headers[0].name = "Content-Type";
    req.headers[0].name_len = 12;
    req.headers[0].value = type;
    req.headers[0].value_len = sizeof type - 1;
    req.num_headers = 1;
    KlAllocator allocator = kl_allocator_default();
    KlHttpMultipartConfig options = {0};
    options.max_total_size = sizeof wire;
    KlHttpBodyReader *reader = kl_http_body_reader_multipart(&allocator, &req, &options);
    assert(reader != NULL);
    if (pre_intern) lua_pushstring(vm, payload);
    assert(reader->on_data(reader, wire, (size_t)count) == 0);
    reader->on_complete(reader);
    const char *view = NULL;
    size_t length = 0;
    assert(kl_http_multipart_next(reader, NULL, &view, &length) == KL_HTTP_MP_EVT_PART_BEGIN);
    assert(kl_http_multipart_next(reader, NULL, &view, &length) == KL_HTTP_MP_EVT_PART_DATA);
    assert(view && length == strlen(payload));
    const char *copy = lua_pushlstring(vm, view, length);
    assert(copy != view);
    if (pre_intern) assert(copy == lua_tostring(vm, -2));
    assert(kl_http_multipart_next(reader, NULL, &view, &length) == KL_HTTP_MP_EVT_PART_END);
    assert(kl_http_multipart_next(reader, NULL, &view, &length) == KL_HTTP_MP_EVT_DONE);
    reader->destroy(reader);
    lua_gc(vm, LUA_GCCOLLECT);
    assert(strcmp(lua_tostring(vm, -1),payload) == 0);
    lua_settop(vm, 0);
}

int main(void) {
    lua_State *vm = luaL_newstate();
    assert(vm);
    exercise(vm, "uninterned-part", 0);
    exercise(vm, "interned-part", 1);
    exercise(vm, "long part which exceeds the short-string threshold and needs an independent Lua allocation", 0);
    lua_close(vm);
    return 0;
}
