#include "crust.h"
struct Arena;
struct Item;
CR_TRUST_ARENA_CREATE struct Arena *arena_new(void);
CR_TRUST_ARENA_ALLOC struct Item *item_new(struct Arena *arena);
CR_TRUST_ARENA_RESET void arena_reset(struct Arena *arena);
CR_TRUST_ARENA_DESTROY void arena_drop(struct Arena *arena);
CR_TRUST_MUTATE void change(struct Item *item);
CR_VERIFIED void run(void) {
    CR_ARENA struct Arena *a = arena_new();
    CR_CHILD struct Item *p = item_new(a);
    CR_MUT struct Item *m = p;
    CR_ARENA struct Arena *b = CR_MOVE(a);
    change(m);
    CR_END(m);
    arena_reset(b);
    p = item_new(b);
    change(p);
    arena_drop(CR_MOVE(b));
}
