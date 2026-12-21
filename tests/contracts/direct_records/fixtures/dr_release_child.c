#include "direct.h"

/* A nullable child released by member (outside the direct-record subset). Synthetic. */
void dr_release_child(DirectBuf *br)
{
    if (br->data) {
        pool_free(br->alloc, br->data, br->cap);
        br->data = 0;
    }
}
