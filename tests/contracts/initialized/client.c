struct packet;
struct packet *packet_new(void);
const unsigned char *packet_bytes(struct packet *);
void packet_drop(struct packet *);

void run(void)
{
    struct packet *p = packet_new();
    if (!p) return;
    {
        const unsigned char *view = packet_bytes(p);
        (void)view[0];
    }
    packet_drop(p);
}
