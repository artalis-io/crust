#ifndef DS_PATHWAY_H
#define DS_PATHWAY_H
#include "limited.h"

/* An access path to a reader (the shape of Keel ee63966 on_body's llhttp_t -> LlhttpParser ->
   KlHttpRequest -> body_reader): an opaque `void *` back-pointer, a request pointer, and the nullable
   reader. Synthetic. */
typedef struct { void *data; int flags; } Parser;
typedef struct { struct vbase *reader; size_t seen; } Request;
typedef struct { Request *current; int state; } Session;
#endif
