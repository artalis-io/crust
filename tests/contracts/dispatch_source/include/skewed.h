#ifndef DS_SKEWED_H
#define DS_SKEWED_H
#include "containers.h"

/* A bounded buffer whose layout depends on the including unit's configuration: a unit that defines
   DS_SKEWED_LAYOUT before including this header sees an extra member before len. Same path and content
   in every unit; different layouts. Synthetic. */
typedef struct {
    struct vbase base;
    PoolAllocator *alloc;
    char *data;
#ifdef DS_SKEWED_LAYOUT
    size_t pad;
#endif
    size_t len;
    size_t cap;
    size_t max_size;
} SkewBuf;
#endif
