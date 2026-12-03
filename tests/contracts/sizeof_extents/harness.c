/* Native validation of the sizeof-extent fixtures against the synthetic allocator.
 *
 * The tracker records each base it returns with its requested size. A release
 * must name a live base of this instance with exactly that size. Every
 * acquisition failure schedule is run, and outstanding allocations at exit are
 * violations. Build with AddressSanitizer: -DENTRY=<function>.
 */
#include <stdio.h>
#include <stdlib.h>
#include "sx_alloc.h"

int ENTRY(SxAllocator *);

enum { capacity = 8 };
struct tracker { void *base[capacity]; size_t size[capacity]; int live[capacity]; unsigned requests, fail_at; };
static const char *violation;
static void flag(const char *why) { if (!violation) violation = why; }

static void *take(void *ctx, size_t size) {
    struct tracker *t = ctx;
    if (++t->requests == t->fail_at) return NULL;
    for (unsigned i = 0; i < capacity; ++i)
        if (!t->base[i]) {
            t->base[i] = malloc(size);
            t->size[i] = size;
            t->live[i] = 1;
            return t->base[i];
        }
    flag("tracker capacity");
    return NULL;
}
static void give(void *ctx, void *ptr, size_t size) {
    struct tracker *t = ctx;
    for (unsigned i = 0; i < capacity; ++i)
        if (t->base[i] == ptr && t->live[i]) {
            if (t->size[i] != size) { flag("release size differs from acquisition"); return; }
            t->live[i] = 0;
            free(ptr);
            return;
        }
    flag("base was not acquired from this allocator instance");
}
static void *never(void *ctx, void *p, size_t o, size_t n) {
    (void)ctx; (void)p; (void)o; (void)n;
    flag("unexpected resize");
    return NULL;
}

int main(void) {
    unsigned violating = 0;
    for (unsigned fail_at = 0; fail_at < 4; ++fail_at) {
        struct tracker t = { .fail_at = fail_at };
        SxAllocator a = { take, never, give, &t };
        violation = NULL;
        int r = ENTRY(&a);
        for (unsigned i = 0; i < capacity; ++i)
            if (t.base[i] && t.live[i]) flag("allocation outstanding at exit");
        if (violation) {
            ++violating;
            printf("schedule %u result=%d violation: %s\n", fail_at, r, violation);
        }
    }
    printf("%s: 4 schedules, %u violating\n", violating ? "VIOLATION" : "CLEAN", violating);
    return violating ? 1 : 0;
}

/* Definition for fixtures that declare a file-scope count. */
int count = 4;
