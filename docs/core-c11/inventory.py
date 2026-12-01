"""Reproduce the tracked + unignored working-source census. Outputs go to --out only."""
import argparse, collections, concurrent.futures, gzip, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path

HERE=Path(__file__).resolve().parent
PROJECTS=('keel','hull','bitnet.c','inkleberry','otto')
SUFFIX=set('.c .h .cc .cpp .hpp .cu .cuh .m .mm .metal .wgsl .glsl .s .inc'.split())
def git(root,*args):
    return subprocess.check_output(['git','-C',root,*args]).decode()
def category(project,path):
    parts=Path(path).parts
    if project=='otto' and path in ('shared/src/sh_font_data.c','carta/wasm/src/monaco_pbf.h'): return 'generated data'
    if project=='inkleberry' and path=='src/cuda_abi.h': return 'generated ABI'
    if path=='src/serving/tools/inkling.c' and project=='inkleberry':return 'production'
    if 'vendor' in parts or 'third_party' in parts: return 'vendored'
    if set(parts)&{'tests','test','fuzz','fixtures','bench','benchmarks','eval','verification'}: return 'qualification'
    if set(parts)&{'examples','demos','demo','clay-shards-demo','site','reference'}: return 'demonstration/reference'
    if set(parts)&{'tools','scripts','deploy','dist','templates'}: return 'tooling/distribution'
    if project=='inkleberry' and parts[0]=='cuda':return 'upstream-derived accelerator'
    if project=='otto' and (parts[0]=='docker' or 'data' in parts):return 'tooling/distribution'
    return 'production'
def platform(path):
    hits=re.findall(r'win32|windows|iocp|linux|uring|epoll|kqueue|darwin|posix|cuda|metal|webgpu|neon|avx\d*|wasm|uefi|lwip',path.lower())
    return sorted(set(hits))
def write(path,data):
    if path.suffix=='.gz':
        with gzip.open(path,'wt') as f:json.dump(data,f,separators=(',',':'),sort_keys=True)
    else:path.write_text(json.dumps(data,indent=2,sort_keys=True)+'\n')
def flags(project,root,path):
    dirs=['include','src',str(Path(path).parent)]
    extra=['-D_DARWIN_C_SOURCE']
    if project=='hull':
        dirs+=['vendor/quickjs','vendor/lua','vendor/keel/include','vendor/keel/integrations/tls/mbedtls','vendor/keel/integrations/codec/miniz','vendor/keel/vendor/llhttp','vendor/sh_seal_arena','vendor/mbedtls/include','vendor/mbedtls','vendor/sqlite','vendor/log.c','vendor/sh_arena','vendor/sh_json','vendor/tweetnacl','vendor/stb','vendor','build']
        extra+=['-DHL_QJS_VERSION="'+(root/'vendor/quickjs/VERSION').read_text().strip()+'"','-DMBEDTLS_CONFIG_FILE="hull_config.h"']
    if project=='keel':dirs+=['vendor/llhttp','vendor/llhttp/include','integrations/codec/miniz']
    if project=='bitnet.c':extra+=['-mcpu=apple-m1']
    if project=='inkleberry':dirs+=['vendor/yyjson','vendor/keel/include'];extra+=['-D_FILE_OFFSET_BITS=64']
    if project=='otto':
        dirs+=[str(x.relative_to(root)) for x in sorted(root.glob('*/include'))]+[str(x.relative_to(root)) for x in sorted(root.glob('clayshards/*/include'))]+['vendor','vendor/clay','vendor/miniz','vendor/keel/include','vendor/tre']
    return ['-std=c11',*extra,*['-I'+d for d in dict.fromkeys(dirs) if (root/d).is_dir()]]
def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--workspace',type=Path,required=True);ap.add_argument('--out',type=Path,required=True)
    ap.add_argument('--llvm',type=Path,default=Path('/opt/homebrew/opt/llvm'));ap.add_argument('--jobs',type=int,default=5)
    args=ap.parse_args(); work=args.workspace.resolve();out=args.out.resolve();out.mkdir(exist_ok=True,parents=True)
    clang=args.llvm/'bin/clang';sdk=subprocess.check_output(['xcrun','--show-sdk-path'],text=True).strip()
    meta={'clang':subprocess.check_output([clang,'--version'],text=True),'sdk':sdk,'projects':{}}
    with tempfile.TemporaryDirectory() as tmp:
        plugin=Path(tmp)/'observer.so'
        subprocess.run([args.llvm/'bin/clang++','-std=c++17','-shared','-fPIC','-I'+str(args.llvm/'include'),HERE/'census.cpp','-L'+str(args.llvm/'lib'),'-lclang-cpp','-lLLVM','-o',plugin],check=True)
        for project in PROJECTS:
            root=work/project
            paths=sorted(set(git(root,'ls-files','-co','--exclude-standard','-z').split('\0'))-{''})
            files={};tasks=[];lex={};configs={}
            for path in paths:
                p=root/path
                if p.suffix.lower() not in SUFFIX or not p.is_file():continue
                data=p.read_bytes(); code=data.decode(errors='replace'); role=category(project,path)
                files[path]=dict(role=role,loc=len(code.splitlines()),sha256=hashlib.sha256(data).hexdigest(),
                                 language=p.suffix,platform_name_hints=platform(path))
                if role not in ('production','upstream-derived accelerator'):continue
                if p.suffix=='.c' and role=='production':
                    tasks.append(('native-survey',path,flags(project,root,path)))
                # Lexical preprocessing counts include inactive branches; never added to AST counts.
                for pat in ('define','include','if','ifdef','ifndef','elif','pragma'):
                    lines=[i for i,line in enumerate(code.splitlines(),1) if re.match(r'^\s*#\s*'+pat+r'\b',line)]
                    if lines:lex.setdefault(path,{})[pat]=lines
            # Deliberately different feature settings on selected translation units.
            alts={'otto':('SG_HAS_THREADS','surge/'),'hull':('HL_ENABLE_WASM','src/hull/runtime/lua/mod_buffer.c'),
                  'bitnet.c':('BN_FORCE_SCALAR','src/quant/q4_scalar.c')}
            if project in alts:
                flag,prefix=alts[project]
                tasks += [(flag,f,[*opts,'-D'+flag]) for _,f,opts in list(tasks) if f.startswith(prefix)]
            native=list(tasks)
            # Cross-target syntax probes use actual target headers, never fake _WIN32 on Darwin.
            for prof,f,opts in native:
                if prof != 'native-survey':continue
                if project=='bitnet.c' and ('avx' in f or f.endswith('_x86.c')):
                    tasks.append(('x86-avx2-darwin',f,[o for o in opts if not o.startswith('-mcpu=')]+
                                  ['-target','x86_64-apple-darwin','-mavx2','-mfma','-mf16c']))
                if project in ('keel','otto','hull') and (any(k in f.lower() for k in ('win32','windows','iocp')) or f=='shared/src/sh_worker_pool.c'):
                    tasks.append(('mingw-x64',f,[o for o in opts if o!='-D_DARWIN_C_SOURCE']+
                                  ['-target','x86_64-w64-windows-gnu','--sysroot=/opt/homebrew/opt/mingw-w64/toolchain-x86_64/x86_64-w64-mingw32']))
            sourceset=set(k for k,v in files.items() if v['role']=='production')
            def inspect(task):
                profile,f,opts=task
                sysroot=[] if profile=='mingw-x64' else ['-isysroot',sdk]
                cmd=[clang,*opts,*sysroot,'-fsyntax-only','-Wno-everything','-ferror-limit=2','-Xclang','-load','-Xclang',plugin,'-Xclang','-add-plugin','-Xclang','census','-Xclang','-plugin-arg-census','-Xclang',root,root/f]
                p=subprocess.run(cmd,cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=100)
                return task,p.returncode,p.stderr.decode(errors='replace')[:1000],p.stdout
            entries={};status=[]
            with concurrent.futures.ThreadPoolExecutor(args.jobs) as pool:
                for (profile,f,opts),rc,error,raw in pool.map(inspect,tasks):
                    cfg=hashlib.sha256(json.dumps(opts).encode()).hexdigest()[:14];configs[cfg]=opts
                    status.append(dict(profile=profile,source=f,config=cfg,success=rc==0,diagnostic=error if rc else ''))
                    if rc:continue
                    rows=entries.setdefault(profile,set())
                    for line in raw.decode(errors='replace').splitlines():
                        fields=line.split('\t',5)
                        if len(fields)==6 and fields[0] in sourceset:rows.add(line)
            summary={}
            with gzip.open(out/(project+'-sites.tsv.gz'),'wt') as output:
                output.write('profile\tfile\tline\tcolumn\tfunction\tkind\tdetail\n')
                for profile,rows in entries.items():
                    inventory=collections.defaultdict(lambda:[0,set(),set(),[],collections.Counter()])
                    for row in sorted(rows):
                        output.write(profile+'\t'+row+'\n')
                        f,l,c,fn,k,detail=row.split('\t',5);bucket=inventory[k];bucket[0]+=1;bucket[1].add(f)
                        if fn:bucket[2].add(fn)
                        if len(bucket[3])<3:bucket[3].append(f+':'+l)
                        if k in ('scalar_decl','integer_conversion','arithmetic','bitwise','assignment','pointer_integer','pointer_decl','attribute'):bucket[4][detail]+=1
                    summary[profile]={k:dict(sites=a,files=len(b),functions=len(c),examples=d,details=e) for k,(a,b,c,d,e) in inventory.items()}
            write(out/(project+'-source.json.gz'),files);write(out/(project+'-preprocessor.json.gz'),lex)
            write(out/(project+'-ast.json'),summary);write(out/(project+'-commands.json.gz'),dict(flags=configs,tus=status))
            meta['projects'][project]=dict(head=git(root,'rev-parse','HEAD').strip(),origin=git(root,'remote','get-url','origin').strip(),
                tracked_changes=git(root,'status','--porcelain','--untracked-files=no').splitlines(),
                submodules=git(root,'submodule','status').splitlines(),source_roles=dict(collections.Counter(v['role'] for v in files.values())),
                profiles={p:[sum(row['success'] for row in status if row['profile']==p),sum(row['profile']==p for row in status)] for p in set(r['profile'] for r in status)})
            write(out/'snapshot.json',meta);print(project,meta['projects'][project]['profiles'],flush=True)
if __name__=='__main__':main()
