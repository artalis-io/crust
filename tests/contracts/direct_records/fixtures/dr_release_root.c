#include "direct.h"

/* The lent record released (a root release). Synthetic. */
void dr_release_root(DirectBuf *br)
{
    pool_free(br->alloc, br, sizeof(DirectBuf));
}
