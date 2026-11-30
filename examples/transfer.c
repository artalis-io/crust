#include "crust.h"

struct Packet;
CR_TRUST_CREATE struct Packet *packet_new(void);
CR_TRUST_DESTROY void packet_drop(struct Packet *packet);
CR_TRUST_INSPECT void packet_inspect(struct Packet *packet);

CR_VERIFIED void consume_packet(int inspect) {
    CR_OWN struct Packet *first = packet_new();
    CR_OWN struct Packet *last = CR_MOVE(first);
    if (inspect)
        packet_inspect(last);
    packet_drop(CR_MOVE(last));
}
