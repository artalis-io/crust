"""Conservative affine entailment for checked, representable integer expressions."""
from dataclasses import dataclass, field
from enum import Enum
from math import gcd
from schema import Unsupported, need, obligation

def poly(value):
    kind, *args = value.term
    if kind == "constant":
        return {None:args[0]}
    if kind in ("parameter","entry"):
        return {value.term:1}
    if kind in ("sum","difference"):
        return add(poly(args[0]), poly(args[1]), 1 if kind == "sum" else -1)
    if kind == "product":
        a,b = args
        if a.term[0] == "constant":
            a,b = b,a
        if b.term[0] == "constant":
            return {k:x*b.term[1] for k,x in poly(a).items()}
    # Uninterpreted captures (e.g. modulo casts) retain identity; callers
    # supply target-type interval bounds and no extra equalities.
    return {value.term:1}

def add(a,b,multiplier=1):
    out=a.copy()
    for k,n in b.items():
        out[k]=out.get(k,0)+multiplier*n
    return {k:n for k,n in out.items() if n}

def le(a,b,strict=False):
    return add(add(poly(a),poly(b),-1),{None:int(strict)})

def contradiction(premises):
    """Eliminate variables while accumulating a nonnegative premise combination.

    Hash proportional rows together but scale a retained row only by a divisor
    shared with its derivation. Thus every intermediate weight stays integral.
    """
    pending = [(row, {i: 1}) for i, row in enumerate(premises)]
    while pending:
        rows = []
        seen = set()
        for coefficients, weights in pending:
            row = {k: v for k, v in coefficients.items() if v}
            if all(k is None for k in row):
                if row.get(None, 0) > 0:
                    return [weights.get(i, 0) for i in range(len(premises))]
                continue
            factor = gcd(*row.values())
            key = frozenset((k, v//factor) for k, v in row.items())
            if key not in seen:
                seen.add(key)
                divisor = gcd(factor, *weights.values())
                rows.append(({k:v//divisor for k,v in row.items()},
                             {k:v//divisor for k,v in weights.items()}))
        if not rows:
            break
        variables = set().union(*(row.keys() for row, _ in rows)) - {None}
        def cost(k):
            return sum(r.get(k,0)>0 for r,_ in rows)*sum(r.get(k,0)<0 for r,_ in rows)
        key = min(variables,key=lambda x:(cost(x),repr(x)))
        pos = [(r,w) for r,w in rows if r.get(key,0)>0]
        neg = [(r,w) for r,w in rows if r.get(key,0)<0]
        pending = [(r,w) for r,w in rows if not r.get(key,0)]
        need(len(pending)+len(pos)*len(neg)<=512, "affine proof budget exceeded")
        for a, aw in pos:
            for b, bw in neg:
                m, n = -b[key], a[key]
                combined = add({k:v*m for k,v in a.items()}, b, n)
                weights = add({k:v*m for k,v in aw.items()}, bw, n)
                need(all(v.bit_length() <= 2048 for v in (*combined.values(), *weights.values())),
                     "affine coefficient budget exceeded")
                pending.append((combined, weights))
    return None


def impossible(rows):
    return contradiction(rows) is not None


def affine_certificate(rows, weights):
    variables = sorted(set().union(*(row.keys() for row in rows))-{None}, key=repr)
    vector = [len(variables), len(rows), *weights]
    for row in rows:
        vector.extend(row.get(k, 0) for k in [None, *variables])
    need(len(variables) <= 128 and len(rows) <= 512 and all(len(str(v)) <= 155 for v in vector),
         "affine witness budget exceeded")
    return {"variables": [repr(k) for k in variables], "combination": " ".join(map(str, vector))}


# The normalized term keys numerical equality. Derivation records how C obtained
# that value, including exact conversions which can be elided for equality.
@dataclass(frozen=True)
class Value:
    term: tuple
    type: str
    derivation: tuple = field(default=(), compare=False, repr=False)


class Decision(Enum):
    ESTABLISHED = "established"
    CONTRADICTED = "contradicted"
    UNKNOWN = "unknown"
    UNSUPPORTED = "unsupported"


RANKS = {"char": 1, "short": 2, "int": 3, "long": 4, "long long": 5}
COMPARE = {"==": "eq", "!=": "ne", "<": "lt", ">": "gt", "<=": "le", ">=": "ge"}
INVERSE = {"<": ">=", ">": "<=", "<=": ">", ">=": "<", "==": "!=", "!=": "=="}
SWAP = {"<": ">", ">": "<", "<=": ">=", ">=": "<=", "==": "==", "!=": "!="}
BINARY = {"+": "add", "-": "sub", "*": "mul", "/": "div", "%": "rem", "<<": "shl", ">>": "shr", **COMPARE}


def rank(t):
    return RANKS.get(t.removeprefix("unsigned ").removeprefix("signed "), 0)


def premises(p):
    rows = list(p.facts)
    for key, (low, high) in p.bounds.items():
        rows.extend(({key: -1, None: low}, {key: 1, None: -high}))
    return rows


def refine(p, a, b, op, unsigned):
    """Intersect one path with one converted comparison (overapproximate !=)."""
    if op in ("<", "<=", "=="):
        p.facts.append(le(a, b, op == "<"))
    if op in (">", ">=", "=="):
        p.facts.append(le(b, a, op == ">"))
    if op == "!=" and unsigned:
        if a.term == ("constant", 0):
            p.facts.append(le(a, b, True))
        if b.term == ("constant", 0):
            p.facts.append(le(b, a, True))
    if a.term == b.term and op in ("!=", "<", ">"):
        p.facts.append({None: 1})


def refine_interval(path, x, y, op):
    """Intersect a single parameter box with a constant comparison."""
    if x.term[0] != "parameter" or y.term[0] != "constant":
        return
    lo, hi = path.bounds[x.term]
    n = y.term[1]
    l, h = {"<": (lo, n-1), "<=": (lo, n), ">": (n+1, hi), ">=": (n, hi),
            "==": (n, n), "!=": (lo, hi)}[op]
    if max(lo, l) <= min(hi, h):
        path.bounds[x.term] = max(lo, l), min(hi, h)


class Scalars:
    """Pure transfers on target-typed values and supplied per-path premises."""
    def __init__(self, widths):
        self.widths = widths

    def integer(self, n, t, literal=False):
        need(t in self.widths and rank(t), "unsupported integer type: " + t)
        lo, hi = self.widths[t]
        need(lo <= n <= hi, "unrepresentable integer literal or size")
        return Value(("constant", n), t, ("lit",) if literal else ())

    def interval(self, p, v):
        kind, *args = v.term
        if kind == "constant":
            return args[0], args[0]
        if kind in ("parameter", "entry"):
            return p.bounds[v.term]
        if kind == "cast":
            # The residue belongs to the intermediate conversion type even
            # after an exact widening changed the final expression type.
            _, maximum = self.widths[args[1]]
            low, high = self.interval(p, args[0])
            if low == high:
                residue = low % (maximum + 1)
                return residue,residue
            return (low, high) if 0 <= low <= high <= maximum else (0, maximum)
        if kind in ("sum", "difference", "product"):
            a, b = self.interval(p, args[0])
            c, d = self.interval(p, args[1])
            if kind == "sum":
                return a+c, b+d
            if kind == "difference":
                return a-d, b-c
            corners = (a*c, a*d, b*c, b*d)
            return min(corners), max(corners)
        raise Unsupported("unmodeled scalar interval")

    def decide(self, p, a, b, strict=False, attest=None, box=None):
        """Classify a <= b (or a < b) under exactly p's premises."""
        try:
            if not rank(a.type) or a.type != b.type:
                return Decision.UNSUPPORTED
            lo, hi = self.interval(p, a)
            low, high = self.interval(p, b)
            if hi + int(strict) <= low:
                if box:
                    box("lt" if strict else "le",a,b)
                return Decision.ESTABLISHED
            if high + int(not strict) <= lo:
                if box:
                    box("le" if strict else "lt",b,a)
                return Decision.CONTRADICTED
            rows = premises(p)
            for negation, result in ((le(b,a,not strict), Decision.ESTABLISHED),
                                     (le(a,b,strict), Decision.CONTRADICTED)):
                combined = [*rows, negation]
                weights = contradiction(combined)
                if weights is not None:
                    if attest is not None:
                        attest(combined, weights)
                    return result
            return Decision.UNKNOWN
        except Unsupported:
            return Decision.UNSUPPORTED

    def convert(self, p, v, t, preserve=False, explicit=False, box=None):
        need(rank(v.type) and rank(t) and t in self.widths, "unsupported numeric conversion")
        low, high = self.interval(p, v)
        lo, hi = self.widths[t]
        term = v.term
        if not lo <= low <= high <= hi:
            need(not preserve, "initialized-resource profile requires a value-preserving integer conversion")
            need(lo == 0, "implementation-defined signed conversion")
            term = ("constant", v.term[1] % (hi+1)) if v.term[0] == "constant" else ("cast", v, t)
        result = Value(term, t, ("explicit_cast" if explicit else "implicit_cast", v))
        if box and v.term[0] != "constant":
            if lo <= low <= high <= hi:
                box("fits:" + self.type_token(t),v)
            else:
                box("fit:" + self.type_token(t),result)
        return result

    def index(self, n, t, size):
        value = self.integer(n, t, literal=True)
        need(0 <= n <= self.widths[size][1], "unrepresentable byte offset")
        return value

    def unary(self, p, op, a, t):
        need(a.term[0] == "constant" and a.type == t and rank(t) >= 3, "unsupported unary promotion")
        x = a.term[1]
        lo, hi = self.widths[t]
        need(op == "-" or (op == "~" and lo == 0), "unsupported unary expression")
        z = -x if op == "-" else hi-x
        need(lo <= z <= hi, "unrepresentable unary expression")
        return Value(("constant", z), t, ("neg" if op == "-" else "inv", a))

    def promote(self, t):
        need(t in self.widths and rank(t), "unsupported integer promotion: " + t)
        if rank(t) >= rank("int"):
            return t
        lo, hi = self.widths[t]
        int_lo, int_hi = self.widths["int"]
        return "int" if int_lo <= lo and hi <= int_hi else "unsigned int"

    def operand_types(self, op, left, right):
        """Expected types *after* C promotions and usual arithmetic conversions."""
        a, b = self.promote(left), self.promote(right)
        if op in ("<<", ">>"):
            return a, b
        if a == b:
            return a, b
        # Order by rank; among equal ranks the unsigned operand is last.
        a, b = sorted((a,b), key=lambda t: (rank(t), self.widths[t][0] == 0))
        if self.widths[a][0] < 0 or self.widths[b][0] == 0 or self.widths[b][1] >= self.widths[a][1]:
            return b, b
        unsigned = "unsigned " + b
        return unsigned, unsigned

    def equal(self, p, a, b, attest=None, box=None):
        if a.type != b.type or not rank(a.type):
            return Decision.UNSUPPORTED
        if a.term == b.term:
            return Decision.ESTABLISHED
        lower = self.decide(p, a, b, attest=attest, box=box)
        upper = self.decide(p, b, a, attest=attest, box=box)
        if lower == upper == Decision.ESTABLISHED:
            return Decision.ESTABLISHED
        if Decision.CONTRADICTED in (lower, upper):
            return Decision.CONTRADICTED
        return Decision.UNSUPPORTED if Decision.UNSUPPORTED in (lower, upper) else Decision.UNKNOWN

    def operands(self, op, a, b, t):
        need(op in BINARY and rank(a.type) >= 3 and rank(b.type) >= 3,
             "missing integer promotion or unsupported operator")
        need(op in ("<<", ">>") or a.type == b.type, "missing usual arithmetic conversions")
        need(t == ("int" if op in COMPARE else a.type), "incorrect arithmetic result type")

    def binary(self, p, op, a, b, t, relational=True, attest=None, box=None):
        self.operands(op, a, b, t)
        source = (BINARY[op], a, b)
        lo, hi = self.widths[t]
        if op in ("<<", ">>"):
            need(b.term[0] == "constant" and lo == 0 and 0 <= b.term[1] < hi.bit_length(),
                 "unsupported shift")
        if a.term[0] == b.term[0] == "constant":
            x, y = a.term[1], b.term[1]
            if op in ("/", "%"):
                need(y != 0 and not (lo < 0 and x == lo and y == -1), "undefined integer division")
                q = abs(x) // abs(y) * (-1 if (x < 0) != (y < 0) else 1)
                z = q if op == "/" else x - q*y
            elif op in COMPARE:
                z = int({"<": x<y, ">": x>y, "<=": x<=y, ">=": x>=y, "==": x==y, "!=": x!=y}[op])
            else:
                z = {"+": lambda:x+y, "-": lambda:x-y, "*": lambda:x*y,
                     "<<": lambda:x<<y, ">>": lambda:x>>y}[op]()
            obligation(lo <= z <= hi, "constant arithmetic overflow")
            return Value(("constant", z), t, source)
        if op == "<<":
            b = self.integer(1 << b.term[1], t)
            op = "*"
        if op in ("+", "-"):
            need(relational, "unmodeled symbolic arithmetic")
            if b.term == ("constant", 0):
                return Value(a.term, t, source)
            if op == "+" and a.term == ("constant", 0):
                return Value(b.term, t, source)
            value = Value(("sum" if op == "+" else "difference", a, b), t, source)
        else:
            need(op == "*" and lo == 0, "unmodeled symbolic arithmetic")
            value = Value(("product", a, b), t, source)
        l, h = self.interval(p, value)
        # Intersections with path inequalities are allowed only after both
        # representability obligations for the mathematical operation hold.
        if lo <= l and h <= hi:
            if box:
                box("fit:" + self.type_token(t),value)
        else:
            need(relational, "arithmetic has no established representable result")
            for left,right in ((self.integer(lo,t),value),(value,self.integer(hi,t))):
                need(self.decide(p,left,right,attest=attest,box=box) == Decision.ESTABLISHED,
                     "arithmetic has no established representable result")
        return value

    def type_token(self, t):
        lo, hi = self.widths[t]
        bits = hi.bit_length() + int(lo < 0)
        return f"{'s' if lo < 0 else 'u'}{bits}r{rank(t)}"

    def profile(self):
        return "integer_profile " + " ".join(str(self.widths["unsigned " + t][1].bit_length())
                                             for t in RANKS)

    def box_witness(self, path, goal, *values):
        """Postfix proof of an interval judgment, relative to named input boxes."""
        inputs = {}
        words = []
        def emit(v):
            lo,hi = self.interval(path,v)
            t = self.type_token(v.type)
            k,*args = v.term
            if k == "constant":
                words.append(f"lit:{t}:{lo}")
            elif v.derivation and v.derivation[0] in ("explicit_cast","implicit_cast"):
                emit(v.derivation[1])
                words.append(f"cast:{t}:{lo}:{hi}")
            elif v.derivation and v.derivation[0] in ("add","sub","mul"):
                op,left,right = v.derivation
                emit(left)
                emit(right)
                words.append(f"math_{op}:{t}:{lo}:{hi}")
            elif k in ("entry","parameter"):
                key = repr(v.term)
                ident = inputs.setdefault(key,len(inputs))
                words.append(f"var:{t}:{ident}:{lo}:{hi}")
            elif k in ("sum","difference","product"):
                emit(args[0])
                emit(args[1])
                op = {"sum":"add","difference":"sub","product":"mul"}[k]
                words.append(f"math_{op}:{t}:{lo}:{hi}")
            else:
                raise Unsupported("unsupported interval witness term")
            need(len(words)<=512, "interval witness budget exceeded")
        for value in values:
            emit(value)
        words.append("math_" + goal)
        return {"inputs":list(inputs),"postfix":" ".join(words)}

    def witness(self, value):
        """Serialize only closed expressions derived entirely from source literals."""
        if value.term[0] != "constant" or not value.derivation:
            return None
        pending = [(value, False)]
        words = []
        while pending:
            node, done = pending.pop()
            if node.term[0] != "constant" or not node.derivation or node.derivation[0]=="invariant":
                return None
            op, *children = node.derivation
            if not done:
                pending.append((node, True))
                pending.extend((child, False) for child in reversed(children))
            else:
                name = "cast" if op in ("implicit_cast", "explicit_cast") else op
                words.append(f"{name}:{self.type_token(node.type)}:{node.term[1]}")
            need(len(words) + len(pending) <= 1024, "arithmetic witness expression too large")
        need(len(words) <= 512, "arithmetic witness expression too large")
        return " ".join(words)
