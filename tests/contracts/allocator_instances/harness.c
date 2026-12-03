/* Independent native validation of the allocator-instance fixtures.
 *
 * Each tracker is one allocator instance: its context records the live bases
 * it returned and their sizes. Release through a tracker must name a base that
 * this tracker returned, still live, with its recorded size. Two descriptors
 * built from identical callbacks but different contexts are distinct
 * instances. The entry is linked against the production dispatch functions.
 *
 * Build: -DENTRY=<function> -DARITY=1|2 [-DDISTINCT_CALLBACKS] plus the
 * interface header (-DKEEL or -DBITNET).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#if defined(KEEL)
#include <keel/allocator.h>
typedef KlAllocator Descriptor;
#elif defined(BITNET)
#include "bn_alloc.h"
typedef BnAllocator Descriptor;
#endif

#if ARITY == 1
int ENTRY(Descriptor *);
#else
int ENTRY(Descriptor *, Descriptor *);
#endif

enum { capacity = 8 };
struct tracker {
    const char *name;
    void *base[capacity];
    size_t size[capacity];
    int live[capacity];
    unsigned requests, fail_at;
};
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
    if (!ptr) { flag("null base passed to free hook"); return; }
    for (unsigned i = 0; i < capacity; ++i)
        if (t->base[i] == ptr && t->live[i]) {
            if (t->size[i] != size) { flag("release size differs from acquisition"); return; }
            t->live[i] = 0;
            free(ptr);
            return;
        }
    for (unsigned i = 0; i < capacity; ++i)
        if (t->base[i] == ptr) { flag("release of a retired allocation lifetime"); return; }
    flag("base was not acquired from this allocator instance");
}
static void *never(void *ctx, void *p, size_t o, size_t n) {
    (void)ctx; (void)p; (void)o; (void)n;
    flag("unexpected resize");
    return NULL;
}
/* Same behaviour, different callback identity. */
static void *take2(void *ctx, size_t size) { return take(ctx, size); }
static void give2(void *ctx, void *ptr, size_t size) { give(ctx, ptr, size); }

/* A third instance whose context a fixture may install into a descriptor. */
static struct tracker spare = { .name = "spare" };
void *spare_context = &spare;

static void outstanding(struct tracker *t) {
    for (unsigned i = 0; i < capacity; ++i)
        if (t->base[i] && t->live[i]) flag("allocation outstanding at exit");
}

int main(void) {
    unsigned schedules = 0, violating = 0;
    /* fail_at: 0 = never fail, n = the n-th request to that instance fails. */
    for (unsigned fa = 0; fa < 4; ++fa)
        for (unsigned fb = 0; fb < (ARITY == 2 ? 4u : 1u); ++fb) {
            struct tracker a = { .name = "a", .fail_at = fa }, b = { .name = "b", .fail_at = fb };
            Descriptor da = { take, never, give, &a };
#ifdef DISTINCT_CALLBACKS
            Descriptor db = { take2, never, give2, &b };
#else
            Descriptor db = { take, never, give, &b };
#endif
            violation = NULL;
#if ARITY == 1
            int r = ENTRY(&da);
            (void)db;
#elif defined(ALIASED)
            int r = ENTRY(&da, &da); /* both formals name one descriptor object */
            (void)db;
#else
            int r = ENTRY(&da, &db);
#endif
            outstanding(&a);
            outstanding(&b);
            ++schedules;
            if (violation) {
                ++violating;
                printf("schedule a=%u b=%u result=%d violation: %s\n", fa, fb, r, violation);
            }
        }
    printf("%s: %u schedules, %u violating\n", violating ? "VIOLATION" : "CLEAN", schedules, violating);
    return violating ? 1 : 0;
}
