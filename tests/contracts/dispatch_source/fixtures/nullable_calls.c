#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* M1.2: nullable-entry direct providers and their callers, over the access path c->req.reader (the reader may be
   null; its connection is premised live). Synthetic. */

/* A nullable provider in S2's shape: no reader, nothing to do (1); otherwise an E2 write, an imported read-only
   query, and the reader fed through its interface. */
static int peek_owed(SConn *c, const char *at, size_t len)
{
    struct vbase *r = c->req.reader;
    if (!r)
        return 1;
    c->cut = 1;
    if (sconn_resumed(c))
        return 2;
    if (r->feed(r, at, len) < 0)
        return -1;
    return 0;
}

/* A nullable provider without a dispatch, over a record whose owned child may be null (E1 classes from both
   child states). */
static int peek_flag(SConn *c)
{
    struct vbase *r = c->req.reader;
    if (!r)
        return 1;
    c->cut = 1;
    if (sconn_resumed(c))
        return 2;
    return 0;
}

/* A non-nullable provider (M1's leaf), for the control: called from a nullable caller without a null test. */
static int mark_owed(SConn *c)
{
    c->cut = 1;
    if (sconn_resumed(c))
        return 1;
    return 0;
}

/* Callers. */
int conn_peek(SConn *c, const char *at, size_t len)
{
    (void)peek_owed(c, at, len);
    return 0;
}

int conn_peek_test(SConn *c, const char *at, size_t len)
{
    if (peek_owed(c, at, len) == 1)
        return 1;
    return 0;
}

int conn_flag(SConn *c)
{
    (void)peek_flag(c);
    return 0;
}

int conn_mark_nullable(SConn *c)
{
    (void)mark_owed(c);
    return 0;
}

/* Nested: a nullable provider that itself calls a nullable provider, and its caller. */
static int h_flag(SConn *c)
{
    (void)peek_flag(c);
    return 0;
}

int conn_h(SConn *c)
{
    (void)h_flag(c);
    return 0;
}
