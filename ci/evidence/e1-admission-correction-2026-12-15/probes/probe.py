import sys, json, subprocess, tempfile
from pathlib import Path
src = Path("/Users/mark/artalis.io/src/crust/tests/contracts/dispatch/graphs.py").read_text()
head = src[:src.index("# name, caller graph, expected verdict")]
sys.argv = ["graphs.py", "--kernel", sys.argv[1], "--lean", sys.argv[2], "--modules", sys.argv[3]]
g = {"__file__": "/Users/mark/artalis.io/src/crust/tests/contracts/dispatch/graphs.py", "__name__": "probe"}
exec(compile(head, "graphs.py", "exec"), g)
borrowed = g["borrowed"]; opts = g["opts"]
SETNULL_COMPLETE = "block 0\n  set_null 3 @10\n  dispatch 8 1 1 - - - none @11 1 1\nblock 1\n  return_int 0\n"
RELEASE_COMPLETE = ("block 0\n  shared 1 13 @10\n  load_descriptor 13 0 0 256 0 @10\n  end 13 @10\n  define_int 0 @10\n"
                    "  release_sized 3 0 member 0 3 ulong 64 448 0 3 @10\n  dispatch 8 1 1 - - - none @11 1 1\n"
                    "block 1\n  return_int 0\n")
RELEASE_ONLY = ("block 0\n  shared 1 13 @10\n  load_descriptor 13 0 0 256 0 @10\n  end 13 @10\n  define_int 0 @10\n"
                "  release_sized 3 0 member 0 3 ulong 64 448 0 3 @10\n  edges 1\nblock 1\n  return_int 0\n")
REL_NULL_COMPLETE = ("block 0\n  shared 1 13 @10\n  load_descriptor 13 0 0 256 0 @10\n  end 13 @10\n  define_int 0 @10\n"
                     "  release_sized 3 0 member 0 3 ulong 64 448 0 3 @10\n  set_null 3 @10\n  dispatch 8 1 1 - - - none @11 1 1\n"
                     "block 1\n  return_int 0\n")
REL = ("  shared 1 13 @10\n  load_descriptor 13 0 0 256 0 @10\n  end 13 @10\n  define_int 0 @10\n"
       "  release_sized 3 0 member 0 3 ulong 64 448 1 3 @10\n")
P5 = ("block 0\n  present 3 @9 1 2\nblock 1\n" + REL + "  dispatch 8 1 1 - - - none @11 3 3\n"
      "block 2\n  edges 3\nblock 3\n  return_int 0\n")
P6 = ("block 0\n  present 3 @9 1 2\nblock 1\n" + REL + "  set_null 3 @10\n  edges 2\n"
      "block 2\n  dispatch 8 1 1 - - - none @11 3 3\nblock 3\n  return_int 0\n")
NB = lambda body: borrowed(body, child="nullable", extra="slot 13 loan\n").replace("entry_initialized 2\n", "", 1)
cases = [("P5 nullable child, live branch: released, NOT nulled (store vacant, history retired), then completion",
          NB(P5)),
         ("P6 nullable child, live branch: released and nulled; both branches then completion (consistent)", NB(P6)),("P4 nullable child: release, null the member, then completion (consistent: null and retired)",
          borrowed(REL_NULL_COMPLETE, child="nullable", extra="slot 13 loan\n").replace("entry_initialized 2\n", "", 1)),("P3a release the live child, no dispatch (control for the release)", borrowed(RELEASE_ONLY, extra="slot 13 loan\n")),
         ("P3 release the live child, then completion (zero inputs)", borrowed(RELEASE_COMPLETE, extra="slot 13 loan\n")),
         ("P3n the same, the child premised nullable", borrowed(RELEASE_COMPLETE, child="nullable", extra="slot 13 loan\n").replace("entry_initialized 2\n", "", 1)),("P0 completion, consistent live child", borrowed(g["COMPLETE_ONLY"])),
         ("P1 set_null on the live child, then completion (zero inputs)", borrowed(SETNULL_COMPLETE)),
         ("P2 the same, the child premised nullable", borrowed(SETNULL_COMPLETE, child="nullable").replace("entry_initialized 2\n", "", 1))]
env = {"PATH": "/usr/bin:/bin", "LC_ALL": "C", "LEAN_PATH": str(opts.modules)}
work = Path(tempfile.mkdtemp()); (work / "Run.lean").write_text("import ResourceCFG\n")
for name, text in cases:
    p = work / "c.ir"; p.write_text(text)
    n = subprocess.run([opts.kernel], input=text, capture_output=True, text=True)
    l = subprocess.run([opts.lean, "--run", str(work / "Run.lean"), "invocation", str(p)], cwd=work, env=env, capture_output=True, text=True)
    print(name, "| native rc", n.returncode, (n.stdout + n.stderr).strip()[:160].replace("\n", " "), "| Lean", l.stdout.strip()[:120], l.stderr.strip()[:200])
