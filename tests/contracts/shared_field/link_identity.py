"""R5 experiment on a controlled arm64 Mach-O link. Produces no import permission."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def linked_definition(link_map, symbol):
    # The driver produced the map in the same private directory as the objects.
    objects, remainder = link_map.split("# Object files:\n")[1].split("# Sections:\n")
    files = dict(re.findall(r"^\[\s*(\d+)\] (.+)$", objects, re.M))
    symbols = remainder.split("# Symbols:\n")[1].split("# Dead Stripped Symbols:")[0]
    (address, size, index), = re.findall(
        rf"^(0x[0-9A-Fa-f]+)\s+(0x[0-9A-Fa-f]+)\s+\[\s*(\d+)\] {re.escape(symbol)}$",
        symbols, re.M)
    return int(address, 16), int(size, 16), Path(files[index]).resolve()


def experiment(clang, objdump, tmp):
    caller = HERE/"caller.c"
    original = HERE/"inspection.c"
    flags = ["-std=c11","-O0","-g0","-fno-lto","-I",ROOT/"include"]
    caller_obj = tmp/"caller.o"
    subprocess.run([clang,*flags,"-c",caller,"-o",caller_obj],check=True)
    results = {}
    for variant, old, new in [
        ("original", None, None),
        ("substituted_member", "input->accepted", "input->deferred"),
        ("incompatible_record_tag", "struct counters", "struct other_tag"),
    ]:
        src = original
        if old is not None:
            src = tmp/"alternative.c"
            assert old in original.read_text()
            src.write_text(original.read_text().replace(old,new))
        obj = tmp/"provider.o"
        binary = tmp/"application"
        mapfile = tmp/"link.map"
        subprocess.run([clang,*flags,"-c",src,"-o",obj],check=True)
        subprocess.run([clang,caller_obj,obj,"-Xlinker","-map","-Xlinker",mapfile,"-o",binary],check=True)
        mapping = mapfile.read_text()
        assert "# Arch: arm64\n" in mapping
        dest,_,provider_obj = linked_definition(mapping,"_inspect")
        start,length,main_obj = linked_definition(mapping,"_main")
        assert provider_obj == obj.resolve() and main_obj == caller_obj.resolve()
        code = subprocess.check_output([objdump,"--no-show-raw-insn","-d",binary],text=True)
        sites = [int(pc,16) - start for pc,target in re.findall(
            r"^\s*([0-9a-f]+):\s+bl\s+0x([0-9a-f]+)\b",code,re.M)
            if start <= int(pc,16) < start + length and int(target,16) == dest]
        assert len(sites) == 5
        results[variant] = dict(provider_source_sha256=digest(src),provider_object_sha256=digest(obj),
                                direct_call_offsets=sites)
    assert results["original"]["provider_object_sha256"] != results["substituted_member"]["provider_object_sha256"]
    assert results["original"]["provider_object_sha256"] == results["incompatible_record_tag"]["provider_object_sha256"]
    return dict(compiler=subprocess.check_output([clang,"--version"],text=True).splitlines()[0],
                target=subprocess.check_output([clang,"-dumpmachine"],text=True).strip(),
                caller_source_sha256=digest(caller),caller_object_sha256=digest(caller_obj),
                results=results,scope="native link observation only",cross_unit_import="closed")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--clang",required=True,type=Path)
    parser.add_argument("--objdump",required=True,type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(experiment(args.clang,args.objdump,Path(work)),indent=2))
