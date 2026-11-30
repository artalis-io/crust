"""Construction-side facts for a mutable package, over native unsigned size terms."""
from verify import require


class SizeOrder:
    """Closure of x <= y and x < y. A strict cycle denotes an empty path."""
    def __init__(self, comparisons, terms):
        names = set(terms) | {"0"}
        for lhs, rhs, _ in comparisons:
            names.update((lhs, rhs))
        require(len(names) <= 32, "constructor order budget exceeded")
        self.edges = {}
        def edge(x, y, strict):
            self.edges[x,y] = max(strict, self.edges.get((x,y), -1))
        for x in names:
            edge(x,x,0)
            edge("0",x,0)
            for y in names:
                if x.isdecimal() and y.isdecimal() and int(x) <= int(y):
                    edge(x,y,int(int(x) < int(y)))
        for lhs,rhs,greater in comparisons:
            if greater:
                edge(rhs,lhs,1)
            else:
                edge(lhs,rhs,0)
        for k in sorted(names):
            for x in names:
                for y in names:
                    if (x,k) in self.edges and (k,y) in self.edges:
                        edge(x,y,max(self.edges[x,k], self.edges[k,y]))
        self.empty = any(self.edges[x,x] for x in names)

    def entails(self, x, y, strict=False):
        return self.empty or self.edges.get((x,y), -1) >= int(strict)


def establish(run, fields, method):
    spec = run.s
    def size(role):
        name = method[role]
        require(any(f["name"] == name and f["type"]["qualType"] == "size_t"
                    for f in run.p.fields("concrete")), "invalid invariant metadata field: " + role)
        return run.scalar(fields[(name,)])
    require(len({method["used"],method["limit"],spec["child_size"]}) == 3,
            "invariant roles require distinct fields")
    used,limit = size("used"),size("limit")
    extent = run.scalar(fields[(spec["child_size"],)])
    installed = fields.get((spec["projection"],method["member"]))
    targets = run.p.functions.get(method["target"],[])
    require(installed and any(installed == ("fn",t["id"]) for t in targets),
            "constructor did not install the checked mutable method")
    terms = [used,limit,extent]
    order = SizeOrder(run.comparisons,terms)
    if order.empty:
        return "infeasible"
    require(order.entails(used,"0") and order.entails("0",extent,True),
            "factory must establish empty initialized prefix and positive storage extent")
    bounded = SizeOrder([*run.comparisons,(limit,"0",True)],terms)
    require(bounded.entails(extent,limit), "positive limit does not bound constructed allocation")
    require(limit.startswith("arg") and limit[3:].isdecimal(),
            "public limit must be captured directly from a factory argument")
    return {"established":True,"limit_argument":int(limit[3:])}
