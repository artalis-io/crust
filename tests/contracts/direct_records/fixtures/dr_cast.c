#include "direct.h"

/* A cast of the direct receiver to another record (a container-of attempt). Synthetic. */
int dr_cast(DirectBuf *br)
{
    OtherBuf *o = (OtherBuf *)br;
    if (o->len > o->cap)
        return -1;
    return 0;
}
