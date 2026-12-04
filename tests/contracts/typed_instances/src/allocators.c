/* Native implementations for the qualification harness. Each acquisition is
 * aligned to the interface's declared guarantee; each release checks that the
 * size equals the acquired size and that the releasing interface instance is
 * the acquiring one. A violation is reported by a non-zero exit. */
#include "pool.h"
#include "arena.h"
#include <stdio.h>
#include <stdlib.h>

struct block { void *base; size_t size; const void *owner; };
static struct block blocks[64];
static int failing = -1, acquisitions;

void ti_fail_acquisition(int n) { failing = n; acquisitions = 0; }

static void *acquire(const void *owner, size_t size, size_t alignment) {
    if (acquisitions++ == failing) return NULL;
    void *p = aligned_alloc(alignment, (size + alignment - 1) / alignment * alignment);
    for (int i = 0; i < 64; i++)
        if (!blocks[i].base) { blocks[i] = (struct block){p, size, owner}; return p; }
    abort();
}

static void release(const void *owner, void *base, size_t size) {
    for (int i = 0; i < 64; i++)
        if (blocks[i].base == base) {
            if (blocks[i].size != size || blocks[i].owner != owner) {
                fprintf(stderr, "release mismatch\n");
                exit(3);
            }
            blocks[i].base = NULL;
            free(base);
            return;
        }
    abort();
}

int ti_outstanding(void) {
    int n = 0;
    for (int i = 0; i < 64; i++) n += blocks[i].base != NULL;
    return n;
}

void *pool_alloc(PoolAllocator *pool, size_t size) { return acquire(pool, size, 16); }
void pool_free(PoolAllocator *pool, void *base, size_t size) { release(pool, base, size); }
void *arena_get(size_t bytes, ArenaHandle *arena) { return acquire(arena, bytes, 8); }
void arena_put(void *base, size_t bytes, ArenaHandle *arena) { release(arena, base, bytes); }
