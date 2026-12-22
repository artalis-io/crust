#include <string.h>
#include "partial.h"

/* A whole-record operation (covers tracked and unmodeled bytes). Synthetic. */
int pr_whole(PartBuf *br)
{
    memset(br, 0, sizeof(PartBuf));
    return 0;
}
