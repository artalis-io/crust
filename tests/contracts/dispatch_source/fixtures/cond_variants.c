#include "members.h"
#include "pool_resize.h"
#include <stddef.h>

/* M1: a leaf callee (no dispatch or call of its own), verified as its own function: an E2 write and an imported
   read-only call over the access path c->req.reader. Synthetic. */
static int mark_owed(SConn *c)
{
    c->cut = 1;
    if (sconn_resumed(c))
        return 1;
    return 0;
}

/* S1-C control: the test's polarity reversed. Synthetic. */
int xreq_reversed(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    if (c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: the condition value reassigned before its test. Synthetic. */
int xreq_reassigned(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    c = xreq_conn(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: a call between the read and the test. Synthetic. */
int xreq_intervening(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    xreq_touch(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: the null condition value dereferenced in the selected branch. Synthetic. */
int xreq_deref(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        c->cut = 1;
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: the null condition value used beyond its test (discarded). Synthetic. */
int xreq_extra_use(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        (void)c;
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: the condition value read through another accessor than the bound one. Synthetic. */
int xreq_other_acc(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn_other(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}

/* S1-C control: the condition value read through an accessor whose body is not exactly the load. Synthetic. */
int xreq_extra_acc(XReq *r, const char *at, size_t len)
{
    SConn *c = xreq_conn_extra(r);
    if (!c) {
        if (r->reader) {
            if (r->reader->feed(r->reader, at, len) < 0)
                return -1;
        }
        return 0;
    }
    (void)mark_owed(c);
    return 0;
}
