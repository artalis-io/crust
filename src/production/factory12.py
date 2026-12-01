"""Discharge the boundary-span and empty-footprint preconditions at factory allocation."""
from functools import reduce
from pathlib import Path
import json
import re

from construction10 import verify as factory_suffix
from search_prefix import signed_difference
from terms12 import Terms, function
from verify import body, kids, one, require, typ, walk

HERE = Path(__file__).resolve().parent
FACTORY = "kl_http_body_reader_multipart"
SIGNATURES = {
    FACTORY:"KlHttpBodyReader *(KlAllocator *, const KlHttpRequest *, void *)",
    "kl_allocator_ops_valid":"int (const KlAllocator *)",
    "kl_http_request_header_len":"const char *(const KlHttpRequest *, const char *, size_t *)",
    "kl_req_strlen":"size_t (const char *)",
    "mp_find_param":"const char *(const char *, size_t, const char *, size_t)",
    "mp_quote_close":"const char *(const char *, size_t)",
    "kl_ascii_strncasecmp":"int (const char *, const char *, size_t)",
}


def check_prefix(ast, width, diff_type, bound):
    functions, targets = {}, {}
    for name,sig in SIGNATURES.items():
        functions[name], aliases = function(ast,name,sig,internal=name != FACTORY)
        targets.update(aliases)
    def statements(name):
        fn=functions[name]
        t=Terms(ast,fn,targets)
        return [t.expr(s) for s in kids(body(fn))]

    require(statements("kl_allocator_ops_valid") ==
            ["ret(&&(&&(&&(a,arrow(a,malloc)),arrow(a,realloc)),arrow(a,free)))"],
            "allocator capability guard does not establish all hooks")
    zero="[IntegralCast:int->size_t](0)"
    require(statements("kl_req_strlen") == [f"var[size_t](n,{zero})","while(at(s,n),++(n))","ret(n)"],
            "unknown name length computation")
    header="at(arrow(req,headers),i)"
    require(statements("kl_http_request_header_len") == [
        "var[size_t](nlen,call(kl_req_strlen,name))",
        f"for(var[int](i,0),_,<(i,arrow(req,num_headers)),++(i),seq(if(&&(==(dot({header},name_len),nlen),"
        f"==(call(kl_ascii_strncasecmp,dot({header},name),name,nlen),0)),seq(if(out_len,=(*(out_len),"
        f"dot({header},value_len))),ret(dot({header},value))))))","ret(null)"],
        "header lookup must return the value and extent of the same selected entry")
    lookup=functions["kl_http_request_header_len"]
    fields=Terms(ast,lookup,targets).fields
    required={"num_headers":"int","name":"const char *","name_len":"size_t","value":"const char *","value_len":"size_t"}
    for m in walk(body(lookup)):
        if m.get("kind") == "MemberExpr":
            d=fields[m["referencedMemberDecl"]]
            if d["name"]=="headers":
                require(re.fullmatch(r"struct .+\[[1-9][0-9]*\]",typ(d)), "header table must be a fixed array")
            else:
                require(typ(d)==required[d["name"]], "unexpected header member representation")
    size=lambda n:f"[IntegralCast:int->size_t]({n})"
    promote=lambda e:f"[IntegralCast:char->int]({e})"
    distance=lambda a,b:f"[IntegralCast:__ptrdiff_t->size_t](-({a},{b}))"
    def separators(byte,guard=None):
        pure=[f"!=({promote(byte)},ch{k})" for k in (59,32,9,13,10)]
        return reduce(lambda a,b:f"&&({a},{b})",([guard] if guard else []) + pure)
    expected=[
        "if(||(!(call(kl_allocator_ops_valid,alloc)),!(req)),ret(null))",
        f"var[size_t](ct_len,{zero})",
        'var[const char *](ct,call(kl_http_request_header_len,req,"Content-Type",&(ct_len)))',
        "if(!(ct),ret(null))",'var[const char *](prefix,"multipart/form-data")',
        f"var[const size_t](prefix_len,{size(19)})","if(<(ct_len,prefix_len),ret(null))",
        "if(!=(call(kl_ascii_strncasecmp,ct,prefix,prefix_len),0),ret(null))",
        f"if(>(ct_len,prefix_len),seq(var[char](next,at(ct,prefix_len)),if({separators('next')},ret(null))))",
        f'var[const char *](bp,call(mp_find_param,ct,ct_len,"boundary=",{size(9)}))',
        "if(!(bp),ret(null))",f"var[size_t](bp_remain,-(ct_len,{distance('bp','ct')}))",
        "var[const char *](bnd,_)","var[size_t](bnd_len,_)",
        f"if(&&(>(bp_remain,{zero}),==({promote('*(bp)')},ch34)),seq(++(bp),--(bp_remain),"
        f"var[const char *](end,call(mp_quote_close,bp,bp_remain)),if(!(end),ret(null)),=(bnd,bp),"
        f"=(bnd_len,{distance('end','bp')})),seq(=(bnd,bp),=(bnd_len,{zero}),"
        f"while({separators('at(bnd,bnd_len)','<(bnd_len,bp_remain)')},++(bnd_len))))",
    ]
    fn=functions[FACTORY]
    statements_in_factory=kids(body(fn))
    t=Terms(ast,fn,targets)
    require([t.expr(s) for s in statements_in_factory[:len(expected)]] == expected,
            "factory prefix or boundary extent differs from the checked rule")
    for n in walk(body(fn)):
        if n.get("kind")=="BinaryOperator" and n.get("opcode")=="-" and "*" in typ(kids(n)[0]):
            require(n["type"].get("desugaredQualType",typ(n))==diff_type,
                    "pointer difference has incompatible native type")
    suffix=factory_suffix(ast,*[json.loads((HERE/p).read_bytes()) for p in ("multipart.json","construction10.json")],
                          width,json.loads((HERE/"keel-window.json").read_bytes()))
    require(statements_in_factory[len(expected)]["range"]["begin"].get("offset")==suffix["entry_offset"],
            "unaccounted statement between boundary computation and allocation cut")
    require(suffix["guarded_boundary_bytes"] == 70,"boundary limit differs from parser induction")
    return {"function":FACTORY,"guarded_boundary_bytes":suffix["guarded_boundary_bytes"],"owned_before_cut":0,"entry_offset":suffix["entry_offset"],
            "initialized_window":suffix["window_at_publication"],"ptrdiff_max":bound,
            "bounded_span_derivation":["the matched header provides the pointer and count from the same entry",
                "a successful parameter search returns an offset in [0,ct_len]; ct_len <= PTRDIFF_MAX",
                "opening quote consumes one byte only on a positive remainder; closing quote lies in the resulting suffix",
                "unquoted loop examines a byte only at index < remainder; increment cannot exceed remainder",
                "successor guard rejects empty and oversized spans before allocating; all earlier null exits own nothing"],
            "discharged_cut_obligations":suffix["assumptions"][:2],
            "requires":["stable live allocator and callable hooks for any allocation; returned parent is disjoint from request inputs",
                        "valid request, num_headers within initialized fixed array; header names and values readable for their own lengths",
                        "selected Content-Type extent <= native PTRDIFF_MAX; request span remains live across allocator calls",
                        *suffix["assumptions"][2:]],
            "imports":["checked mp_find_param, mp_quote_close and kl_ascii_strncasecmp summaries",
                       "same-TU constructor suffix and matching destructor inventory"]}


def verify(tx,source,audit):
    roles=json.loads((HERE/"multipart.json").read_text())
    names=[*SIGNATURES,roles["destructor"],roles["release"],*roles["clear_helpers"],"kl_malloc"]
    ast,deps=tx.parse(source,audit,names)
    diff,_,bound=signed_difference(tx)
    report=check_prefix(ast,tx.size_width(),diff,bound)
    from metadata12 import verify as check_metadata
    imported=check_metadata(tx,source,audit)
    require(imported["status"]=="verified_with_trust" and imported["ptrdiff_max"]==bound,
            "incompatible constructor helper domain")
    report["range_contracts"]={f:imported["range_contracts"][f] for f in
                               ("mp_find_param","mp_quote_close","kl_ascii_strncasecmp")}
    report.update(configuration=tx.profile,dependencies=deps,validated_ast_operands=tx.operand_coverage)
    return report
