struct resource;
void dispose(struct resource *);
void release_one(struct resource *value) {
    dispose(value);
}
