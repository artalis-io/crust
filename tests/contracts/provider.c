typedef __SIZE_TYPE__ size_t;
void *domain_get(size_t);
void domain_put(void *);
struct rack {
    size_t slots;
    void **first;
    void **second;
};
void discard_rack(struct rack *);

struct rack *make_rack(void)
{
    struct rack *r = domain_get(sizeof(struct rack));
    if (!r) return 0;
    r->slots = 2;
    r->first = domain_get(r->slots * sizeof(void *));
    if (!r->first) {
        domain_put(r);
        return 0;
    }
    r->second = domain_get(r->slots * sizeof(void *));
    if (!r->second) {
        domain_put(r->first);
        domain_put(r);
        return 0;
    }
    return r;
}
