"""Check straight-line prefix-view handoffs at named event returns in a production TU."""
import argparse
from itertools import product
import json
from pathlib import Path
import subprocess

from multipart import record
from translation import Translation, sha
from verify import body, kids, one, parameters, require, typ, unwrap, walk


def ref(n):
    n = unwrap(n, ("LValueToRValue",))
    require(n.get("kind") == "DeclRefExpr", "expected an unmodified binding")
    return n["referencedDecl"]["id"]


def export_preconditions(counter):
    return [
        "At this cut the identified private local denotes an exclusively owned multipart reader satisfying its destructor invariant, with a live backing generation and initialized cursor window.",
        "At length derivation the delimiter length is at least one. A nonnull match comes from the same backing array in the current initialized window and its distance from cursor fits ptrdiff_t. " + counter,
        "Output parameters are null or valid, writable, disjoint out-places outside all package storage and other retained capabilities. Incoming frame has no conflicting loan or asynchronous access."]


def check_exports(ast, spec):
    roles = {"function","event_type","event","concrete","object","cursor","pending","counter",
             "output_view","output_length","count_bindings","window_length","delimiter_length","match_pointer"}
    require(set(spec)==roles, "unknown export overlay roles")
    top = kids(ast)
    fn, = [f for f in top if f.get("kind")=="FunctionDecl" and f.get("name")==spec["function"] and body(f)]
    require(typ(fn).startswith(spec["event_type"]+" (") and not fn.get("variadic"), "event return signature")
    sizes = [n for n in top if n.get("kind")=="TypedefDecl" and n.get("name")=="size_t"]
    require(len(sizes)==1 and one(sizes[0]).get("kind")=="BuiltinType" and
            typ(sizes[0]) in {"unsigned int","unsigned long","unsigned long long"}, "unsigned native size_t required")
    members = {f.get("name"):f for f in kids(record(top,spec["concrete"])) if f.get("kind")=="FieldDecl"}
    selected = {}
    for key,expected in [("cursor","char *"),("pending","size_t"),("counter","size_t"),
                         ("window_length","size_t"),("delimiter_length","size_t")]:
        f = members[spec[key]]
        require(typ(f)==expected and not kids(f) and not f.get("isBitfield"), "unsupported export field")
        selected[f["id"]]=key
    require(len(selected)==5, "overlapping export fields")
    params = {p["name"]:p for p in parameters(fn)}
    outputs = {}
    for key,expected in [("output_view","const char **"),("output_length","size_t *")]:
        p = params[spec[key]]
        require(typ(p)==expected and not kids(p), "unsupported output parameter")
        outputs[p["id"]]=key
    all_nodes = list(walk(body(fn)))
    parents = {child["id"]:parent for parent in all_nodes for child in kids(parent) if child.get("id")}
    def local_binding(name,expected):
        matches = [n for n in all_nodes if n.get("kind")=="VarDecl" and n.get("name")==name]
        require(len(matches)==1 and typ(matches[0])==expected and not matches[0].get("storageClass"),
                "expected unique local input at cut")
        return matches[0]["id"]
    root = local_binding(spec["object"],spec["concrete"]+" *")
    binding_names = spec["count_bindings"]
    require(isinstance(binding_names,list) and 0<len(binding_names)<=8 and len(set(binding_names))==len(binding_names),
            "expected distinct length binding for each terminal handoff")
    lengths = {local_binding(name,"size_t"):name for name in binding_names}
    event_ids = {n["id"] for decl in top if decl.get("kind")=="EnumDecl"
                 for n in kids(decl) if n.get("kind")=="EnumConstantDecl" and n.get("name")==spec["event"]}
    require(len(event_ids)==1,"ambiguous event declaration")

    def member(n):
        require(n.get("kind")=="MemberExpr" and n.get("isArrow") and ref(one(n))==root,
                "expected field of the private package")
        key = n["referencedMemberDecl"]
        require(key in selected,"outside checked package fields")
        return selected[key]

    def returns_event(st):
        if st.get("kind")!="ReturnStmt" or len(kids(st))!=1:
            return False
        expr=one(st)
        if expr.get("kind")=="ImplicitCastExpr" and expr.get("castKind")=="IntegralCast" and typ(expr)==spec["event_type"]:
            expr=one(expr)
        return expr.get("kind")=="DeclRefExpr" and expr["referencedDecl"]["id"] in event_ids

    by_id = {n["id"]:n for n in all_nodes if "id" in n}
    require(not any(n.get("kind") in {"GotoStmt","IndirectGotoStmt","LabelStmt","GCCAsmStmt","MSAsmStmt"}
                    for n in all_nodes),"unmodeled alternate entry to event cut")

    def operand(n):
        n=unwrap(n,("LValueToRValue",))
        if n.get("kind")=="MemberExpr":
            return member(n)
        if n.get("kind")=="ImplicitCastExpr" and n.get("castKind")=="IntegralCast" and typ(n)=="size_t":
            n=one(n)
        if n.get("kind")=="IntegerLiteral" and n["value"] in {"0","1"}:
            return int(n["value"])
        if n.get("kind")=="DeclRefExpr":
            return n["referencedDecl"]["id"]
        require(n.get("kind")=="BinaryOperator" and n.get("opcode") in {">","-"},"unsupported length derivation")
        a,b=kids(n)
        return (n["opcode"],operand(a),operand(b))

    def prefix_guards(stmts):
        # On a path that reaches the suffix each of these pure tests fell through.
        # Calls in returned expressions belong to other exits, outside this judgment.
        for st in stmts:
            require(st.get("kind")=="IfStmt" and len(kids(st))==2,"effect before event handoff")
            test,early=kids(st)
            require(early.get("kind")=="ReturnStmt","expected unconditional early-exit guard")
            for n in walk(test):
                require(n.get("kind") in {"BinaryOperator","ImplicitCastExpr","IntegerLiteral","MemberExpr",
                                          "DeclRefExpr","ParenExpr"} and not any(q in typ(n).split() for q in ("volatile","_Atomic")),
                        "effect in path condition")
                if n.get("kind")=="BinaryOperator":
                    require(n.get("opcode") in {"&&","||",">","-"},"side effect or unsupported condition")

    def derivation(block,count,cut):
        decl=by_id[count]
        declaration=parents[count]
        scope=parents[declaration["id"]]
        require(declaration.get("kind")=="DeclStmt" and len(kids(declaration))==1 and
                scope.get("kind")=="CompoundStmt" and kids(scope)[0]["id"]==declaration["id"],
                "count requires first dominating declaration")
        conditional=parents[scope["id"]]
        require(conditional.get("kind")=="IfStmt" and kids(conditional)[1]["id"]==scope["id"],
                "count is not on checked positive branch")
        if scope["id"]==block["id"]:
            remainder=("-","delimiter_length",1)
            require(operand(one(decl))==("-","window_length",remainder) and
                    operand(kids(conditional)[0])==(">","window_length",remainder),
                    "tail-preservation arithmetic mismatch")
            prefix_guards(kids(block)[1:cut])
            return "window_length - (delimiter_length - 1) on strict-greater branch"
        match=ref(kids(conditional)[0])
        pointer=by_id[match]
        require(pointer.get("kind")=="VarDecl" and pointer.get("name")==spec["match_pointer"] and
                typ(pointer)=="const char *" and not pointer.get("storageClass"),"missing match pointer test")
        cast=one(decl)
        require(cast.get("kind")=="CStyleCastExpr" and cast.get("castKind")=="IntegralCast" and typ(cast)=="size_t" and
                operand(one(cast))==("-",match,"cursor"),"pointer distance does not describe the current prefix")
        inner=parents[block["id"]]
        require(inner["id"]==kids(scope)[1]["id"] and inner.get("kind")=="IfStmt" and
                kids(inner)[1]["id"]==block["id"] and operand(kids(inner)[0])==(">",count,0),
                "match length requires a dominating positive test")
        prefix_guards(kids(block)[:cut])
        return "positive representable same-object match distance from cursor"

    sites=[]
    seen=set()
    for ret in filter(returns_event,all_nodes):
        block=parents[ret["id"]]
        statements=kids(block)
        require(block.get("kind")=="CompoundStmt" and statements[-1]["id"]==ret["id"],"nonterminal event handoff")
        starts=[i for i,st in enumerate(statements) if st.get("kind")=="CompoundAssignOperator" and
                kids(st)[0].get("referencedMemberDecl")==members[spec["counter"]]["id"]]
        require(len(starts)==1,"unique counter update required at cut")
        cut=starts[0]
        update=statements[cut]
        left,right=kids(update)
        count=ref(right)
        require(update.get("opcode")=="+=" and typ(update)=="size_t" and
                member(left)=="counter" and count in lengths and count not in seen,
                "counter must advance by the exported count")
        formula=derivation(block,count,cut)
        seen.add(count)
        for view,length in product((False,True),repeat=2):
            enabled={"output_view":view,"output_length":length}
            written=set()
            def execute(st):
                kind=st.get("kind")
                if kind=="CompoundStmt":
                    for child in kids(st):
                        execute(child)
                    return
                if kind=="IfStmt":
                    cond,arm=kids(st)
                    key=outputs.get(ref(cond))
                    require(key in enabled,"unknown side-effect or non-output condition")
                    if enabled[key]:
                        execute(arm)
                    return
                require(kind=="BinaryOperator" and st.get("opcode")=="=","unsupported operation at handoff")
                dst,src=kids(st)
                if dst.get("kind")=="UnaryOperator" and dst.get("opcode")=="*":
                    key=outputs.get(ref(one(dst)))
                    require(enabled.get(key),"possibly null output or write outside outputs")
                    if key=="output_view":
                        if src.get("kind")=="ImplicitCastExpr" and src.get("castKind")=="NoOp":
                            require(typ(src)=="const char *","invalid view conversion")
                            src=one(src)
                        require(member(unwrap(src,("LValueToRValue",)))=="cursor","export differs from window cursor")
                    else:
                        require(ref(src)==count,"exported length differs from counter delta")
                else:
                    key=member(dst)
                    require(key=="pending" and ref(src)==count,"deferred consumption differs from exported count")
                require(key not in written,"overwritten result at handoff")
                written.add(key)
            for st in statements[cut+1:-1]:
                execute(st)
            require(written=={"pending"}|{k for k,on in enabled.items() if on},"incomplete output handoff")
        sites.append({"count":lengths[count],"length_derivation":formula,"cut_byte_offset":update["range"]["begin"]["offset"],
                      "nonnull_masks_checked":4,"event":spec["event"]})
    require(seen==lengths.keys(),"missing named direct event handoff")
    return {"status":"verified_with_trust","scope":"terminal statements starting at the reported counter update",
            "function":fn["name"],"sites":sites,
            "entry_assumptions":export_preconditions("The counter plus the derived n fits size_t on entry to its update."),
            "postconditions":[
                "The admitted count definitions and branch tests give 0 < n <= input_len on both direct returns.",
                "Every nonnull pointer output receives the current cursor, every nonnull length output receives n, and deferred consumption equals n.",
                "The part counter increases by n; all allocation identities, capacities, destructor fields and cursor stay unchanged through this suffix.",
                "The returned range is the initialized prefix [cursor,cursor+n). A nonnull pointer output requires a shared loan to be respected by the caller before the next reader mutation."],
            "open":["Call prefix, loop invariants, pointer provenance and containment of search results, decoded delimiter length and the counter precondition at the cut.",
                    "Nonconstant return expressions or calls before the cuts can have other outcomes. No judgment about those paths or caller loan use."]}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for arg in ("clang","audit","source","overlay"):
        parser.add_argument("--"+arg,required=True)
    parser.add_argument("-I",action="append",default=[])
    for arg in ("headers","system"):
        parser.add_argument("--"+arg,action="append",default=[])
    parser.add_argument("--event-helpers", nargs=2, metavar=("INVENTORY","ROLES"), help="also classify reachable explicit return discriminators")
    args=parser.parse_args()
    try:
        overlay=Path(args.overlay).read_bytes()
        require(len(overlay)<=16384,"oversized overlay")
        spec=json.loads(overlay)
        tx=Translation(args.clang,[args.source],args.I,args.headers,args.system)
        try:
            names = [spec["function"]]
            if args.event_helpers:
                from error_frame import check_failures
                from event_results import check_results
                inventory,roles = [json.loads(Path(p).read_bytes()) for p in args.event_helpers]
                names.extend([*roles["functions"], inventory["destructor"], inventory["release"], *inventory["clear_helpers"]])
            ast,deps=tx.parse(args.source,args.audit,names,literal_array_bounds=True)
            report=check_exports(ast,spec)
            if args.event_helpers:
                report["helper_frames"] = check_failures(ast,inventory,roles)
                report["return_discriminators"] = check_results(ast,spec,roles["functions"])
            report.update(configuration=tx.profile,dependencies=deps,overlay_sha256=sha(overlay),audit=tx.audit_events,validated_ast_operands=tx.operand_coverage)
        finally:
            tx.close()
    except (ValueError,KeyError,IndexError,TypeError,OSError,subprocess.SubprocessError,RecursionError) as err:
        print(json.dumps({"status":"unsupported","reason":str(err)}))
        return 1
    print(json.dumps(report,sort_keys=True,indent=2))
    return 0


if __name__=="__main__":
    raise SystemExit(main())
