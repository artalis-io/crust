struct counters {
    int accepted;
    int deferred;
};

int inspect(const struct counters *input)
{
    if (!input)
        return 0;
    return input->accepted;
}
