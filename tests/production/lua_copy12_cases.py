"""Mutate private copies of Lua's admitted string implementation."""
import argparse
from pathlib import Path
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/"src/production"))
from lua_copy12 import verify
from translation import Translation


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("clang","hull","audit","system"):
        parser.add_argument("--"+name,required=True,type=Path)
    opt = parser.parse_args()
    lua = opt.hull.resolve()/"vendor/lua"
    api, strings = lua/"lapi.c", lua/"lstring.c"
    cases = [
        (api,"return getstr(ts);", "return s;", "Lua copy operations"),
        (api,'luaS_new(L, "") : luaS_newlstr(L, s, len)',"luaS_new(L, s) : luaS_newlstr(L, s, len)","Lua copy operations"),
        (api,"setsvalue2s(L, L->top.p, ts);","(void)ts;", "Lua copy operations"),
        (strings,"str[l - 1]","str[l]","Lua copy operations"),
        (strings,"memcmp(str, getshrstr(ts), l * sizeof(char))","memcmp(str, getshrstr(ts), 0)", "Lua copy operations"),
        (strings,"memcpy(getshrstr(ts), str, l * sizeof(char));",
         "{ static const char *saved; saved = str; (void)saved; } memcpy(getshrstr(ts), str, l * sizeof(char));",
         "unsupported local"),
        (strings,"memcpy(getlngstr(ts), str, l * sizeof(char));",
         "memcpy(getlngstr(ts), str, (l-1) * sizeof(char));","Lua copy operations"),
        (strings,"ts = luaS_createlngstrobj(L, l);","ts = luaS_createlngstrobj(L, l-1);", "Lua copy operations"),
        (strings,"totalsize = sizelstring(l);",
         "totalsize = offsetof(TString, hash) + ((l)+1)*sizeof(char);", "allocation offset differs"),
        (strings,"getstr(ts)[l] = '\\0';","getstr(ts)[l+1] = '\\0';","Lua copy operations"),
    ]
    def check(a,b):
        tx = Translation(opt.clang,[a,b],[lua],[lua],[opt.system])
        try: return verify(tx,a,b,opt.audit)
        finally: tx.close()
    original = check(api,strings)
    assert original["status"]=="verified_with_trust" and original["layout"]["declared_tail"]=="char[1]"
    with tempfile.TemporaryDirectory() as tmp:
        for i,(path,old,new,expected) in enumerate(cases):
            source=path.read_text()
            if path==api:
                start=source.index("LUA_API const char *lua_pushlstring")
                end=source.index("LUA_API const char *lua_pushstring",start)
                text=source[start:end]
                assert text.count(old)==1,old
                source=source[:start]+text.replace(old,new)+source[end:]
            else:
                assert source.count(old)==1,old
                source=source.replace(old,new)
            variant=Path(tmp)/f"variant{i}.c"
            variant.write_text(source)
            try: check(variant if path==api else api,variant if path==strings else strings)
            except ValueError as exc:
                assert expected in str(exc),(i,exc)
            else: raise AssertionError(f"mutation accepted: {old}")
    print(f"Lua positive-length copy profile passed; {len(cases)} source mutations rejected")

if __name__=="__main__":
    main()
