"""Generate site-frequency tables and explicit local-body planning screens."""
import collections as C
import gzip,json,re
from pathlib import Path
from inventory import HERE, PROJECTS
D=HERE/'data'
def load(p):
    with (gzip.open(p,'rt') if p.suffix=='.gz' else p.open()) as f:return json.load(f)
# class, present evidence, proposed handling / proof burden
groups=[
('A','scalar_decl integer_conversion arithmetic','Typed integer CFG/Lean for admitted profiles','Retain target types, all intermediate conversions and range obligations. Floating payload operations require separate treatment.'),
('A','bitwise compound_assignment','Arithmetic only for admitted operators','Unsigned modular payload computation; prove shift widths and intended representability for resource uses.'),
('A','pointer_decl address_of dereference member','Restricted declaration and place lowering','Track base, offset, compatible type, alignment and access; no entitlement from unowned pointers.'),
('A','struct aggregate_field assignment','Owned fields in restricted package profiles','General field places and move/initialize operations; preserve partial obligations at joins.'),
('A','InitListExpr DesignatedInitExpr CompoundLiteralExpr','Partial frontend','Lower initialization by actual evaluated subobjects. Block compound literals have storage lifetime; escaping their address fails.'),
('A','ArraySubscriptExpr pointer_arithmetic','Partial view/byte CFG, relational subset','Prove array identity, element-width scaling, representability, bounds and initialized reads.'),
('A','ConditionalOperator short_circuit ForStmt WhileStmt DoStmt SwitchStmt GotoStmt LabelStmt','Branches supported in parts; general loop/switch induction open','Lower original edges and prove effects on each reachable path. Preserve cleanup and fallthrough.'),
('C','inc_dec nested_assignment','Only constrained expressions','Split only when sequencing, conversions, address evaluation and observability agree. Standalone ++ is an ordinary core operation.'),
('B','direct_call','Declaration-bound subset and package-specific contracts','Typed effects at actual arguments; a callable function is not automatically trusted.'),
('B','indirect_call','Selected historical dispatch; no general sealed provider proof','Prove admissible target set and stability. Retention and interference need E.'),
('B','pointer_cast','Exact-type standalone binding; limited projections elsewhere','Restrict to provenance-preserving conversions with proved access type. Isolate raw reinterpretations as D.'),
('D','pointer_integer','General round trips excluded','Use explicit domain bridge for OS or tagged handles; never infer storage lifetime from numeric bits.'),
('D','union union_member','No general active-member calculus','Use checked discriminant plus separate fields if ABI permits. Union membership counts do not measure actual type punning.'),
('D','variadic builtin attribute','Native audit restricts effects; individual primitive rules','Review ABI and executable effects per declaration. Separate ordinary library builtins from compiler intrinsics; pure attributes need no trust.'),
('D','GCCAsmStmt MSAsmStmt vector_type','Outside general CFG','Preserve optimized kernels behind checked footprints; review platform constraints and clobbers.'),
('E','AtomicExpr atomic_type thread_local volatile_read volatile_write','No general memory-order/interference judgment','Require synchronization/retirement or a narrow platform boundary. Volatile is not a synchronization operation.'),
('F','flexible_array','No general tail-layout proof','Exclude implicit trailing extent; consider a described, aligned trailing allocation at a boundary.'),
('A','macro_expansion','Configured preprocessing and operand checks','Admit by expanded semantics, preserve hidden evaluations, configuration and source identity.'),
('A','other_binary','Partial scalar lowering','Comparisons and other operator kinds require type-specific semantics; comma expressions require sequencing.')]
classes={k:(cat,status,rule) for cat,keys,status,rule in groups for k in keys.split()}
# Indicators, not mechanically inferred ownership contracts.
signals={
'heap and cleanup':r'(^|_)(malloc|calloc|alloc|realloc|free|destroy|dispose|deinit)(_|$)',
'region and frontier':r'arena|scratch|pool_alloc|pool_free',
'transfer / reference accounting':r'(^|_)(take|move|retain|release|ref|unref|incref|decref|detach|adopt)(_|$)',
'mapped or protected storage':r'(^|_)(mmap|munmap|mprotect|mapping|unmap|map_file|map_weights)(_|$)|^Virtual(Alloc|Protect|Free)',
'external OS handle':r'^(open|close|socket|accept|connect|dup|fopen|fclose|pipe|CreateFile|CloseHandle|closesocket)$',
'registration / retirement':r'(^|_)(post|cancel|retire|drain|sweep|submit|completion|park|yield|resume|register|unregister)(_|$)|Async$|Synchronize$',
'VM ownership interface':r'^(lua_|luaL_|JS_|js_malloc|js_free)',
'thread / device interference':r'pthread_|^atomic_|^cuda|^wgpu|^MTL|(^|_)(thread|mutex|semaphore|worker|fence|stream_sync|threadpool)(_|$)',
'byte ranges and initialization':r'^(memcpy|memmove|memset|memcmp|strlen|strnlen)$',
'packed or vector kernels':r'^(__builtin_(ia32|neon|wasm)|_mm|vld[1-4]|vst[1-4]|wasm_(i|f|v)[0-9])',
}
def main():
    metadata=load(D/'snapshot.json'); matrices={}; counts={}; levels={}
    for project in PROJECTS:
        files=load(D/(project+'-source.json.gz')); ast=load(D/(project+'-ast.json')); a=ast['native-survey']
        matrices[project]={}
        for profile,features in ast.items():
            for kind,(cls,current,rule) in classes.items():
                bucket=features.get(kind,{'sites':0,'files':0,'functions':0,'examples':[]})
                matrices[project].setdefault(profile,{})[kind]={**bucket,'class':cls,'current':current,'obligation':rule}
        prod={k:v for k,v in files.items() if v['role']=='production'}
        fn=C.defaultdict(set); calls=C.defaultdict(set); sample=C.defaultdict(list); hits=C.Counter(); aff=C.defaultdict(set); fs=C.defaultdict(set)
        with gzip.open(D/(project+'-sites.tsv.gz'),'rt') as f:
            next(f)
            for row in f:
                prof,path,line,col,func,k,detail=row.rstrip('\n').split('\t',6)
                if prof!='native-survey' or not func:continue
                fn[func].add(k)
                if k!='direct_call':continue
                calls[func].add(detail)
                for signal,pat in signals.items():
                    if re.search(pat,detail):
                        hits[signal]+=1;aff[signal].add(func);fs[signal].add(path)
                        if len(sample[signal])<4:sample[signal].append(path+':'+line+' '+detail)
        level=C.Counter(); resources=set().union(*(aff[k] for k in list(signals)[:7]))
        for f,ks in fn.items():
            stage=1
            if ks & {'nested_assignment'}:stage=max(stage,2)
            if f in aff['region and frontier'] or 'aggregate_field' in ks:stage=max(stage,3)
            if ('indirect_call' in ks or f in aff['external OS handle'] or f in aff['VM ownership interface'] or f in aff['mapped or protected storage']):stage=max(stage,4)
            if ks & {'AtomicExpr','atomic_type','thread_local'} or f in aff['thread / device interference'] or f in aff['registration / retirement']:stage=max(stage,5)
            if ks & {'pointer_integer','GCCAsmStmt','MSAsmStmt','union_member','volatile_write','volatile_read'} or f in aff['packed or vector kernels']:stage=6
            level[stage]+=1
        counts[project]=dict(first_party_files=len(prod),first_party_lines=sum(v['loc'] for v in prod.values()),
            c_header_lines=sum(v['loc'] for v in prod.values() if v['language'] in ('.c','.h')),definitions=a['definition']['sites'],
            candidates_resource_signal=len(resources),bodies_per_first_admissible_screen=dict(level),
            signals={s:{'sites':hits[s],'functions':len(aff[s]),'files':len(fs[s]),'examples':sample[s],'callee_pattern':pat} for s,pat in signals.items()})
        levels[project]=[sum(v for k,v in level.items() if k<=n) for n in range(1,6)]
    (D/'matrix.json').write_text(json.dumps(matrices,indent=1)+'\n');(D/'coverage.json').write_text(json.dumps(counts,indent=2)+'\n')
    lines=['# Language inventory','', 'Counts are distinct source sites in error-free native-survey TUs. A repeated header definition is counted once per profile. All five columns use the same observer. **Sites / functions / files**, including global declarations in the site and file counts. Function attribution is unavailable for preprocessing callbacks (shown as a dash). Details include canonical scalar types, conversion pairs and operator spellings. Configuration-specific sites and representative paths are in the [matrix](data/matrix.json).','', '| Construct | '+' | '.join(PROJECTS)+' |','|---|'+'---:|'*5]
    for k in classes:
        cells=[]
        for p in PROJECTS:
            v=matrices[p]['native-survey'][k];cells.append(f"{v['sites']} / {v['functions'] if k!='macro_expansion' else '–'} / {v['files']}")
        lines.append('| '+k+' | '+' | '.join(cells)+' |')
    lines+=['','## Interpretation','','AST union-member accesses do not reveal the active member or prove type punning. Function-pointer declarations are distinguished in pointer_decl.details. The compiler also classifies ordinary library calls as builtins. The integer_conversion bucket includes integral/float conversion boundaries; exact pairs are in the data. A field declared at file scope ordinarily has no enclosing function. Initializer-list sites and designator sites overlap. Pointer arithmetic includes pointer increments and compound additions; one operation can belong to multiple categories. An inline asm statement in an unavailable target contributes zero to that profile. Zero is not evidence that the whole repository avoids the feature.','','The PP manifests list #define, #include, #if, #ifdef, #ifndef, #elif and #pragma line numbers over first-party source, including inactive branches. These are line-oriented directive candidates, unlike native macro expansion records. Macro expansions with identical kind/detail at the same expansion location can coalesce. Counts measure sites, not executed instructions or exact multiplicity in expanded code.','', '## Configurations','', '| Project | Profile | Successful / attempted primary TUs |','|---|---|---:|']
    for p in PROJECTS:
        for n,v in metadata['projects'][p]['profiles'].items():lines.append(f'| {p} | {n} | {v[0]} / {v[1]} |')
    (HERE/'language-inventory.md').write_text('\n'.join(lines)+'\n')
    lines=['# Cross-project requirements matrix','','The per-feature table in the [language inventory](language-inventory.md) gives site/function/file frequency. The [machine-readable matrix](data/matrix.json) joins each feature to target configuration, representative source locations, classification, current implementation and proposed obligation. A code can have a narrower safe subcase.','','| Class | Constructs | Existing support | Design decision |','|---|---|---|---|']
    for cls,features,current,rule in groups:lines.append(f'| {cls} | {features} | {current} | {rule} |')
    lines+=['','## Resource signals','', 'Columns count **distinct direct-call sites** matching the recorded callee patterns. These observable signals are neither disjoint nor counts of semantic ownership transactions. Unwrapped assignments, non-C backends and indirect calls can hide lifecycles. [Matched patterns, locations and affected functions](data/coverage.json) · [Manually traced identities and obligations](data/resource-patterns.json)','', '| Signal | '+' | '.join(PROJECTS)+' |','|---|'+'---:|'*5]
    for s in signals:lines.append('| '+s+' | '+' | '.join(str(counts[p]['signals'][s]['sites']) for p in PROJECTS)+' |')
    lines += ["", "## Priorities across the measured families", "",
              "| Capability | Security and performance stakes | Frontend and proof cost | Adaptation or audited alternative |",
              "|---|---|---|---|",
              "| Typed arithmetic, fields and control flow | Wrong stride, byte count or cleanup edge can invalidate every downstream ownership proof. Hot paths need zero bookkeeping. | Medium to high shared lowering and edge validation; reuse admitted scalar semantics. Loops need inductive state. | Prefer checked products and simple expressions; audit arithmetic helpers only with exact operand widths. |",
              "| Conditional allocation, transfer and initialization | Leaks, duplicate release, stale spans and disclosure of unwritten bytes. Copying can dominate throughput. | Medium declaration binding and high cross-call composition cost; reuse existing CFG operations. | Preserve allocator instance, success discriminator and initialized prefix; isolate actual allocation primitives. |",
              "| Regions and shared backing | Rewind or unmapping can invalidate many aliases. Bulk reclamation and zero-copy model access matter. | Medium frontend work, high proof cost for ordered marks and shared last-release. | Carry mark provenance and map lifetime; defer complex aliasing. |",
              "| Callback tables and VM handles | Wrong target or rooting policy can free live native memory. Indirection often forms part of the ABI. | High contract compatibility and target-stability cost. | Keep sealed tables and explicit roots; audit runtime primitives with failure effects. |",
              "| Retained I/O, device transfers and workers | Late access after teardown. Blanket synchronization can destroy overlap. | High new retirement and interference proof cost. | Keep per-operation completion evidence, audit backend primitives and defer unverifiable clients. |",
              "| SIMD, packed data and foreign kernels | Wrong alignment, lane tail or block size can exceed a valid span. Scalarizing may defeat production performance. | High effort to prove intrinsic or device semantics directly. | Check wrapper geometry and trust narrowly scoped native kernels, retaining architecture-specific testing. |"]
    (HERE/'cross-project-matrix.md').write_text('\n'.join(lines)+'\n')
    lines=['# Verification coverage and uncertainty','','First-party physical LOC includes comments, blank lines, private/public headers and first-party sources in the enumerated native/device language extensions. Columns separate C and headers from the broader native stack. Generated data, retained upstream CUDA, vendor, tests, examples and tools are excluded. Application code written in JS/Lua and other non-survey languages is outside this denominator. The function denominator is distinct first-party definitions observed in successful native-survey C TUs; it excludes failed, inactive and device-language definitions. It is not a total for all platform variants.','','| Project | Production files | Native-stack LOC | .c/.h LOC | Observed definitions | Resource-signal functions | Current whole-function certificates in this stack |','|---|---:|---:|---:|---:|---:|---:|']
    for p in PROJECTS:
        d=counts[p];lines.append(f"| {p} | {d['first_party_files']} | {d['first_party_lines']} | {d['c_header_lines']} | {d['definitions']} | {d['candidates_resource_signal']} | {int(p=='keel')} |")
    lines.append('| Combined | '+' | '.join(str(sum(d[k] for d in counts.values())) for k in ('first_party_files','first_party_lines','c_header_lines','definitions','candidates_resource_signal'))+' | 1 |')
    lines+=['','The one general-engine receipt is the restricted non-null default-family release wrapper at the same Keel revision. No fresh verifier run or whole-repository rejection judgment was performed. Hull historical conditional blocks, external clients, specialized certificates and successful native compilation contribute zero to this column. The existing frozen corpus established four whole-function judgments across 29, three from a library outside this five-project denominator. [Recorded Keel proof](../../tests/ownership_adoption/keel/stdlib_free.receipt.json)','','## Projected local-body candidate pools by scenario','','| Project | Sequential, unchanged | After sequencing adaptations | Plus aggregates/regions | Plus interface/external calls | Plus temporal/concurrency | Outside all screens |','|---|---:|---:|---:|---:|---:|---:|']
    for p in PROJECTS:lines.append('| '+p+' | '+' | '.join(map(str,levels[p]+[counts[p]['definitions']-levels[p][-1]]))+' |')
    lines+=['','These are reproducible **planning estimates of syntactic candidates**, not predicted proof successes. Each function receives the highest applicable screen. Nested direct assignment raises the screen to adaptation. Recognized region calls or nested field declarations raise it to aggregate/region. Indirect calls and known VM, mapping or handle calls require interface effects. Atomic/TLS or thread/device/retirement signals raise it to temporal. Integer/pointer representation bridges, union-member uses, volatile access, inline assembly and matched vector primitives are placed outside these screens pending isolation. The algorithm and exact callee patterns are in summarize.py. It does not recursively propagate requirements through callees or infer an active union variant, accessibility, scalar invariants, allocator provenance, initialized ranges, external footprints or aliasing. Some leaf-looking functions need all of these; other conservative exclusions could pass unchanged. Ownership and pointer uses implicit in types or callbacks can be missed. These counts are neither a lower nor an upper bound on universally provable functions.','','For actual successful proofs, the only defensible observed lower bound is the current certificate column. Within each screened population the possible additional yield ranges from zero to the entire candidate pool until contracts are supplied and checked. A narrower success forecast would require a stratified, blinded pilot over each project and layer, including entire lifecycle paths and failures. Adding support for an already-verifiable caller adds no coverage when the subsystem still cannot retire its last external loan.']
    (HERE/'coverage.md').write_text('\n'.join(lines)+'\n')
if __name__=='__main__':main()
