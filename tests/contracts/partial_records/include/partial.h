#ifndef PR_PARTIAL_H
#define PR_PARTIAL_H
#include <stddef.h>
#include "pool.h"
#include "containers.h"

/* C9: records with enum and function-pointer members (unmodeled storage) beside tracked fields. Synthetic. */
typedef enum { PR_IDLE, PR_BUSY } PrMode;
typedef void (*PrNotify)(void *ctx);

typedef struct {
    PoolAllocator *alloc;
    PrMode mode;                        /* unmodeled (C9) */
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
    void (*on_full)(void *ctx);         /* unmodeled (C9) */
    PrNotify notify;                    /* unmodeled (C9) */
} PartBuf;

/* The embedded designation (P5's own route) with the same unmodeled members. */
typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    PrMode mode;
    char *data;
    size_t len;
    size_t cap;
    size_t max_size;
    PrNotify notify;
} PartEmbedded;
#endif
