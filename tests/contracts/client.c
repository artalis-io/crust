struct rack;
struct rack *make_rack(void);
void discard_rack(struct rack *);

void run(void)
{
    struct rack *r = make_rack();
    if (r) discard_rack(r);
}
