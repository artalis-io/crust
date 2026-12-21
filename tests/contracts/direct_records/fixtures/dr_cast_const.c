#include "direct.h"

/* const cast away, then a write. Synthetic. */
int dr_cast_const(const DirectBuf *br)
{
    ((DirectBuf *)br)->len = 0;
    return 0;
}
