"""Instantiate the parser loop precondition from Hull's NULL route options."""
import argparse
import json
from pathlib import Path
import subprocess

from growth import target_size_type
from loop12 import admit_limits, signed_int_max, verify as check_loop
from multipart import record
from search_prefix import signed_difference
from terms12 import Terms, function
from translation import Translation
from verify import body, kids, one, require, typ

HERE=Path(__file__).resolve().parent
OPTIONS="hl_cap_multipart_effective_config"
FACTORY="hl_cap_multipart_factory"
INNER="kl_http_body_reader_multipart"


def lower(ast):
    cfg=record(kids(ast),"KlHttpMultipartConfig")
    layout=[(v["name"],typ(v)) for v in kids(cfg)]
    require(all(v["kind"]=="FieldDecl" and not kids(v) and not v.get("isBitfield")
                for v in kids(cfg)), "unsupported option storage layout")
    require(dict(layout)=={"max_input_buffer":"size_t","max_headers_size":"size_t","max_part_size":"size_t",
                           "max_parts":"int","max_total_size":"size_t"}, "unknown option fields")
    fn, targets=function(ast,OPTIONS,"void (const KlHttpMultipartConfig *, KlHttpMultipartConfig *)",internal=False)
    sig="KlHttpBodyReader *(KlAllocator *, const KlHttpRequest *, void *)"
    factory, _=function(ast,FACTORY,sig,internal=False)
    for name in ("g_mp_body_limit","g_mp_whole_body_feed"):
        var,=[d for d in kids(ast) if d.get("kind")=="VarDecl" and d.get("name")==name]
        require(var.get("storageClass")=="static" and not var.get("tls") and typ(var)==
                ("int" if name.endswith("feed") else "size_t"), "unqualified global option state")
        targets[var["id"]]=name
    sites=[d for d in kids(ast) if d.get("name")==INNER and d["kind"]=="FunctionDecl"]
    require(len(sites)==1 and typ(sites[0])==sig and not body(sites[0]) and
            sites[0].get("storageClass","extern")=="extern" and
            sites[0].get("mangledName",INNER) in {INNER,"_"+INNER} and all(
                p["kind"]=="ParmVarDecl" and not kids(p) for p in kids(sites[0])),
            "unexpected inner factory ABI")
    targets[sites[0]["id"]]=INNER
    _, local = function(ast,"mp_add_sat","size_t (size_t, size_t)")
    targets.update(local)
    for name in ("__builtin___memset_chk","__builtin_object_size"):
        for d in kids(ast):
            if d.get("kind")=="FunctionDecl" and d.get("name")==name:
                require(not body(d) and any(n["kind"]=="BuiltinAttr" for n in kids(d)), "unknown builtin")
                targets[d["id"]]=name
    helper_terms=Terms(ast,fn,targets)
    helper=helper_terms.expr(body(fn))
    local_terms=Terms(ast,factory,targets)
    pre=[local_terms.expr(n) for n in kids(body(factory))[:4]]
    return helper, pre, layout, fn


def check(ast,provider,width,pm,im):
    helper,pre,layout,fn=lower(ast)
    provider_layout=[(v.get("name"),typ(v)) for v in kids(record(kids(provider),"KlHttpMultipartConfig"))]
    require(layout==provider_layout,"incompatible provider option layout")
    helper_rule,pre_rule=(HERE/"hull_limits12.ir").read_text().rstrip().split("\n\n")
    require(helper==helper_rule and
            "\n".join(pre)==pre_rule,"configuration control or forwarding operands changed")
    # These are the admitted defaulting RHS expressions at the three field
    # stores. Evaluate their actual constants with the C int range at every
    # multiplication. A proven null route object and memset establish zero in
    # all five fields before reaching these guarded assignments.
    def constant(n):
        k=n["kind"]
        if k=="ParenExpr": return constant(one(n))
        if k=="ImplicitCastExpr":
            require(n["castKind"]=="IntegralCast" and typ(n)=="size_t", "unsupported default conversion")
            return constant(one(n))
        if k=="IntegerLiteral":
            require(typ(n)=="int","unexpected default integer type")
            return int(n["value"])
        require(k=="BinaryOperator" and n["opcode"]=="*" and typ(n)=="int","unproved default arithmetic")
        a,b=kids(n)
        value=constant(a)*constant(b)
        require(0<=value<=im,"default overflows native int")
        return value
    defaults={}
    for st in kids(body(fn)):
        if st["kind"]!="IfStmt": continue
        arm=kids(st)[1]
        if arm.get("opcode")!="=": continue
        lhs,rhs=kids(arm)
        # Later whole-body-mode rewrite is unreachable in the admitted frame.
        if lhs.get("kind")!="MemberExpr" or lhs["name"] in defaults: continue
        defaults[lhs["name"]]=constant(rhs)
    require(set(defaults)=={"max_headers_size","max_parts","max_input_buffer"}, "incomplete option defaults")
    # The independent input/header/part cap arm is sufficient for every
    # representable global body limit. Zero is the weakest possible total cap.
    concrete={**defaults,"max_total_size":0,"max_part_size":0}
    require(0<defaults["max_headers_size"]<=pm and 0<defaults["max_input_buffer"]<=pm and
            0<defaults["max_parts"]<=im, "output lacks independent window and part bounds")
    admit_limits(concrete,(1<<width)-1,pm,im)
    return {"status":"verified_with_trust","scope":"null-options default calculation and production wrapper prefix up to inner factory invocation",
            "functions":[OPTIONS,FACTORY],"native_defaults":{**defaults,"max_part_size":0,
                "max_total_size":"g_mp_body_limit (arbitrary initialized size_t)"},
            "requires":["The route supplies NULL user_data, nonnull live allocator and request.",
                        "g_mp_whole_body_feed equals zero throughout the invocation. The initialized body-limit global is stable.",
                        "The wrapper's fresh automatic configuration is writable and exclusive. Runtime linkage selects the checked option helper and provider; the provider consumes the values synchronously."],
            "ensures":["The exact configured automatic object is passed to the actual inner factory with the original allocator and request.",
                       "Positive initialized input/header caps fit PTRDIFF_MAX and positive max_parts fits INT_MAX even when max_part_size is zero."],
            "unverified":["Dynamic nonnull route options, whole-body test mode, global initialization and concurrency outside the call and wrapper suffix."]}


def verify(tx,src,provider,audit):
    ast,ds=tx.parse(src,audit,[OPTIONS,FACTORY])
    prov,ps=tx.parse(provider,audit,[INNER])
    _,_,pm=signed_difference(tx)
    native = target_size_type(tx)
    for unit in (ast,prov):
        fields = kids(record(kids(unit),"KlHttpMultipartConfig"))
        require(all(d["type"].get("desugaredQualType",typ(d))==native for d in fields if typ(d)=="size_t"),
                "configuration size_t disagrees with native type")
    receipt=check(ast,prov,tx.size_width(),pm,signed_int_max(tx))
    limits=dict(receipt["native_defaults"],max_total_size=0)
    loop=check_loop(tx,provider,audit,limits)
    receipt["parser_judgment"] = {"status":loop["status"],"function":loop["function"],
        "scope":loop["scope"],"structured_ir_sha256":loop["structured_ir_sha256"],
        "checked_weakest_total_cap":loop["checked_configuration_substitution"],
        "remaining_parser_preconditions":loop["requires"],"trusted":loop["trusted"]}
    receipt.update(dependencies=ds,provider_dependencies=ps,configuration=tx.profile,
                   validated_ast_operands=tx.operand_coverage)
    return receipt


def admission(hull,clang,audit,system):
    hull=Path(hull).resolve()
    src=hull/"src/hull/cap/body.c"
    provider=hull/"vendor/keel/src/protocols/http/http_body_reader_multipart.c"
    inc=[hull/"include",hull/"vendor/keel/include",hull/"vendor/keel/src"]
    tx=Translation(clang,[src,provider],inc,[],[system])
    try:
        return verify(tx,src,provider,audit)
    finally:
        tx.close()


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for key in ("hull","clang","audit","system"): parser.add_argument("--"+key,required=True)
    try: result=admission(**vars(parser.parse_args()))
    except (ValueError,TypeError,KeyError,IndexError,OSError,subprocess.SubprocessError) as e:
        print(json.dumps({"status":"unsupported","reason":str(e)}))
        return 1
    print(json.dumps(result,sort_keys=True,indent=2))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
