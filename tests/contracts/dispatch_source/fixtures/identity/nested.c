#include "members.h"
#include "paused_result.h"
#include "pool_resize.h"
#include <stddef.h>

/* M1.1 identity control: one unit, whose included paused_result.h is found through the configured include
   directory (identity/a: 1, identity/b: 2), or defined by -DG_PAUSED_RESULT. Synthetic. */
/* M1: level 2 (a callee of h): a declared read and an import in an unmodelled condition, a declared write, then the
   dispatch through the reader (feed_impl, a provider in another unit). Its root is premised non-null. Synthetic. */
static int g(NConn *c, const char *at, size_t len)
{
    if (c->paused || nconn_resumed(c)) {
        c->cut = 1;
        return G_PAUSED_RESULT;
    }
    if (c->req.reader) {
        if (c->req.reader->feed(c->req.reader, at, len) < 0)
            return -1;
    }
    return 0;
}

/* M1: level 1 (a callee of f, a verified caller of g): one more declared write; g's result tested. Synthetic. */
static int h(NConn *c, const char *at, size_t len)
{
    c->owed = 2;
    if (g(c, at, len) < 0)
        return -1;
    return 0;
}

/* M1: the caller under test, at depth 0: applies h's summary (which embeds g's, which embeds feed_impl's) under its
   own null test of the path's value. Synthetic. */
int f(NConn *c, const char *at, size_t len)
{
    if (c->req.reader) {
        if (h(c, at, len) < 0)
            return -1;
    }
    return 0;
}
