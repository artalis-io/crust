/* Additional same-TU caller for the verified static provider. */
int reversed_lifecycle(void)
{
    struct pair *q = malloc(64UL);
    if (!q)
        return 0;
    q->second = malloc(sizeof *q->second);
    if (!q->second) {
        free(q);
        return 0;
    }
    *q->second = 37;
    q->first = malloc(sizeof *q->first);
    if (!q->first) {
        free(q->second);
        free(q);
        return 0;
    }
    release_first(q);
    int observed = *q->second;
    free(q->second);
    free(q);
    return observed != 37;
}
