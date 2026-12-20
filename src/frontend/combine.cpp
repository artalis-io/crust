// Increment D: the native validator of a function's combined conditional contract (`crust combine`).
//
// Composes two independently qualified entry alternatives of one function into its combined receipt
// (`crust.alternatives.v1`), or refuses. The reference validator (src/contracts/combine.py) implements the same checks
// independently; both must emit byte-identical canonical receipts. This validator re-verifies each alternative through
// the native route (this executable's `verify`) and never consumes the reference validator's verdict.
//
// Usage: crust combine REQUEST [--check COMBINED...]
#include "native_route.hpp"

#include <llvm/ADT/StringExtras.h>
#include <llvm/Support/FileSystem.h>
#include <llvm/Support/JSON.h>
#include <llvm/Support/MemoryBuffer.h>
#include <llvm/Support/Path.h>
#include <llvm/Support/Program.h>
#include <llvm/Support/SHA256.h>
#include <llvm/Support/raw_ostream.h>

#include <optional>
#include <regex>
#include <stdexcept>
#include <string>
#include <vector>

namespace crust::frontend {
namespace {
using llvm::json::Array;
using llvm::json::Object;
using llvm::json::Value;

struct Refused : std::runtime_error {
  using std::runtime_error::runtime_error;
};
void need(bool ok, const std::string &reason) {
  if (!ok) throw Refused(reason);
}

std::string sha(llvm::StringRef data) {
  llvm::SHA256 h;
  h.update(data);
  const auto digest = h.final();
  return llvm::toHex(llvm::ArrayRef<uint8_t>(digest.data(), digest.size()), true);
}

std::string canonical(const Value &v) {
  std::string out;
  llvm::raw_string_ostream os(out);
  os << v;  // llvm::json prints compactly with object keys sorted
  os.flush();
  return out + "\n";
}

std::optional<std::string> readText(const std::string &path) {
  auto buffer = llvm::MemoryBuffer::getFile(path);
  if (!buffer) return std::nullopt;
  return (*buffer)->getBuffer().str();
}

Value loadJson(const std::string &path) {
  const auto text = readText(path);
  if (!text) throw Refused("a component receipt or contract is unreadable: " + llvm::sys::path::filename(path).str());
  auto parsed = llvm::json::parse(*text);
  if (!parsed) {
    llvm::consumeError(parsed.takeError());
    throw Refused("a component receipt or contract is unreadable: " + llvm::sys::path::filename(path).str());
  }
  return std::move(*parsed);
}

const Object *obj(const Value *v) { return v ? v->getAsObject() : nullptr; }
const Object &objOr(const Value *v) {
  static const Object empty;
  const auto *o = obj(v);
  return o ? *o : empty;
}
std::string str(const Object &o, llvm::StringRef k) {
  const auto s = o.getString(k);
  return s ? s->str() : std::string();
}
bool equalAt(const Object &a, const Object &b, llvm::StringRef k) {
  const Value *x = a.get(k), *y = b.get(k);
  if (!x || !y) return x == y;
  return *x == *y;
}

size_t skip(const std::string &text, size_t i) {
  while (true) {
    while (i < text.size() && (text[i] == ' ' || text[i] == '\t' || text[i] == '\r' || text[i] == '\n')) ++i;
    if (text.compare(i, 2, "/*") == 0) {
      const auto j = text.find("*/", i + 2);
      i = j == std::string::npos ? text.size() : j + 2;
    } else if (text.compare(i, 2, "//") == 0) {
      const auto j = text.find('\n', i);
      i = j == std::string::npos ? text.size() : j + 1;
    } else {
      return i;
    }
  }
}

std::string escapeRegex(const std::string &s) {
  static const std::regex special(R"([.^$|()\[\]{}*+?\\])");
  return std::regex_replace(s, special, R"(\$&)");
}

struct Point { int64_t declaration = 0, test = 0; std::string formal; };

// The condition's program point, from the source (combine.py program_point).
Point programPoint(const std::string &text, const std::string &function, const std::string &accessor) {
  std::smatch m;
  const std::regex def("\\b" + escapeRegex(function) + "\\s*\\([^)]*\\)\\s*\\{");
  need(std::regex_search(text, m, def), "the function's definition is not found in its unit");
  const size_t i = skip(text, static_cast<size_t>(m.position(0) + m.length(0)));
  const std::regex decl(R"(^(?:const\s+)?[A-Za-z_]\w*\s*\*\s*([A-Za-z_]\w*)\s*=\s*([A-Za-z_]\w*)\s*\(\s*([A-Za-z_]\w*)\s*\)\s*;)");
  std::smatch d;
  const std::string rest = text.substr(i);
  need(std::regex_search(rest, d, decl, std::regex_constants::match_continuous) && d[2].str() == accessor,
       "the condition's program point is not the function's entry read through its accessor");
  const size_t j = skip(text, i + static_cast<size_t>(d.length(0)));
  const std::regex test("^if\\s*\\(\\s*!?\\s*" + escapeRegex(d[1].str()) + "\\s*\\)");
  std::smatch t;
  const std::string rest2 = text.substr(j);
  need(std::regex_search(rest2, t, test, std::regex_constants::match_continuous),
       "the condition's program point is not tested by the next statement");
  auto line = [&](size_t pos) { return static_cast<int64_t>(std::count(text.begin(), text.begin() + pos, '\n') + 1); };
  return {line(i), line(j), d[3].str()};
}

Value stripStatus(const Value *v) {
  Array out;
  if (const auto *a = v ? v->getAsArray() : nullptr)
    for (const auto &x : *a) {
      if (const auto *o = x.getAsObject()) {
        Object c(*o);
        c.erase("status");
        out.push_back(std::move(c));
      } else {
        out.push_back(x);
      }
    }
  return out;
}

std::vector<std::string> strings(const Value *v) {
  std::vector<std::string> out;
  if (const auto *a = v ? v->getAsArray() : nullptr)
    for (const auto &x : *a)
      if (const auto s = x.getAsString()) out.push_back(s->str());
  return out;
}

struct Alt {
  const Object *request;
  Value contracts, native, reference;
  const Object *row = nullptr, *condition = nullptr;
};

Value nativeRoute(const char *argv0, const Object &request, const Object &alt, const std::string &scratch, int k) {
  const auto self = llvm::sys::fs::getMainExecutable(argv0, reinterpret_cast<void *>(&runNativeRoute));
  std::vector<std::string> call{self, "verify", "--function", str(request, "function"), "--contracts",
                                str(alt, "contracts")};
  const auto &cfg = objOr(request.get("configuration"));
  for (const auto &i : strings(cfg.get("includes"))) call.insert(call.end(), {"-I", i});
  for (const auto &s : strings(cfg.get("systems"))) call.insert(call.end(), {"--system", s});
  for (const auto &d : strings(cfg.get("defines"))) call.insert(call.end(), {"-D", d});
  for (const auto &p : strings(alt.get("providers"))) call.insert(call.end(), {"--provider", p});
  call.push_back(str(request, "source"));
  std::vector<llvm::StringRef> args(call.begin(), call.end());
  const std::string out = scratch + "/alternative-" + std::to_string(k) + ".json";
  const std::optional<llvm::StringRef> redirects[] = {std::nullopt, llvm::StringRef(out), llvm::StringRef("/dev/null")};
  llvm::sys::ExecuteAndWait(self, args, std::nullopt, redirects, 3600);
  const auto text = readText(out);
  auto parsed = text ? llvm::json::parse(*text) : llvm::Expected<Value>(llvm::createStringError("none"));
  if (!parsed) {
    llvm::consumeError(parsed.takeError());
    throw Refused("an alternative does not reproduce: the native route produced no receipt");
  }
  return std::move(*parsed);
}

Value combine(const char *argv0, const Object &request) {
  const std::string function = str(request, "function");
  const auto *alts = request.getArray("alternatives");
  need(alts && alts->size() == 2, "the composition needs exactly two alternatives");
  const auto sourceText = readText(str(request, "source"));
  need(sourceText.has_value(), "the function's unit is unreadable");
  const std::string unit = sha(*sourceText);
  std::vector<Alt> loaded;
  loaded.reserve(2);  // built in place: the pointers into each alternative's documents are never moved
  for (const auto &a : *alts) {
    const auto &alt = objOr(&a);
    loaded.push_back(Alt{&alt, loadJson(str(alt, "contracts")), Value(nullptr), Value(nullptr)});
    Alt &x = loaded.back();
    if (const auto *rows = x.contracts.getAsArray())
      for (const auto &r : *rows)
        if (const auto *o = r.getAsObject(); o && o->getString("function") == llvm::StringRef(function)) x.row = o;
    need(x.row != nullptr, "an alternative's contract has no row for the function");
    x.condition = obj(objOr(x.row->get("entry")).get("condition"));
    need(x.condition != nullptr, "an alternative's contract has no entry condition");
    x.native = loadJson(str(alt, "native_receipt"));
    x.reference = loadJson(str(alt, "reference_receipt"));
    const auto &n = objOr(&x.native), &r = objOr(&x.reference);
    need(str(n, "status") == "native_verified" && str(n, "function") == function &&
             str(r, "status") == "verified_with_trust" && str(objOr(r.get("witness")), "verdict") == "accepted",
         "a component receipt is not a qualified verification");
    need(sha(str(objOr(n.get("lowering")), "ir")) == str(n, "graph_sha256") &&
             sha(str(n, "kernel_ir")) == str(n, "kernel_graph_sha256"),
         "a component receipt is modified: its graph digests do not bind its graphs");
    need(str(n, "source_sha256") == unit, "a component receipt is stale: its unit is not the current source");
    need(str(objOr(r.get("source_correspondence")), "graph_sha256") == str(n, "graph_sha256") &&
             str(r, "kernel_graph_sha256") == str(n, "kernel_graph_sha256") && r.get("requires") && n.get("trusted_premises") &&
             *r.get("requires") == *n.get("trusted_premises") && r.get("ensures") && n.get("ensures") &&
             *r.get("ensures") == *n.get("ensures"),
         "a component receipt is modified: the native and reference receipts disagree");
  }
  const auto &na = objOr(&loaded[0].native), &nb = objOr(&loaded[1].native);
  const auto &ca = *loaded[0].condition, &cb = *loaded[1].condition;
  need(str(*loaded[0].row, "function") == str(*loaded[1].row, "function") &&
           str(*loaded[0].row, "linkage") == str(*loaded[1].row, "linkage") && equalAt(na, nb, "source_sha256") &&
           equalAt(na, nb, "compiler") && equalAt(na, nb, "profile"),
       "the alternatives are not the same configured function");
  need(equalAt(ca, cb, "member") && equalAt(ca, cb, "designates") && equalAt(ca, cb, "accessor"),
       "the alternatives' conditions are not the same source-bound value");
  const auto nullA = ca.getBoolean("null"), nullB = cb.getBoolean("null");
  need(nullA && nullB && *nullA != *nullB, "the alternatives' conditions are not complementary");
  const Point point = programPoint(*sourceText, function, str(ca, "accessor"));
  for (const auto &x : loaded) {
    const auto &n = objOr(&x.native);
    size_t propagated = 0, inherited = 0;
    if (const auto *dps = n.getArray("dispatch_providers"))
      for (const auto &d : *dps)
        if (const auto *ps = objOr(&d).getArray("premises"))
          for (const auto &p : *ps) propagated += str(objOr(&p), "disposition") == "propagated";
    for (const auto &p : strings(n.get("trusted_premises")))
      inherited += p.find("[inherited via the direct call of") != std::string::npos;
    need(propagated == inherited, "a component receipt's transitive provenance is incomplete");
  }
  // reproduction through this validator's own route (the native route)
  llvm::SmallString<128> scratch;
  llvm::sys::fs::createUniqueDirectory("crust-combine", scratch);
  int k = 0;
  for (const auto &x : loaded) {
    const Value fresh = nativeRoute(argv0, request, *x.request, scratch.str().str(), k++);
    const auto &f = objOr(&fresh), &n = objOr(&x.native);
    for (const char *key : {"status", "function", "source_sha256", "graph_sha256", "kernel_graph_sha256",
                            "effective_contracts_sha256", "trusted_premises", "ensures"})
      need(equalAt(f, n, key), std::string("an alternative does not reproduce: ") + key);
    need(stripStatus(f.get("dispatch_providers")) == stripStatus(n.get("dispatch_providers")),
         "an alternative does not reproduce: dispatch_providers");
  }
  llvm::sys::fs::remove_directories(scratch);
  const std::string formal = point.formal, member = str(ca, "member");
  std::vector<const Alt *> ordered{&loaded[0], &loaded[1]};
  if (!*nullA) std::swap(ordered[0], ordered[1]);  // the null alternative first
  Array outAlts;
  for (const auto *x : ordered) {
    const bool isNull = *x->condition->getBoolean("null");
    const std::string under = "under " + formal + "->" + member + (isNull ? " == " : " != ") + "NULL: ";
    const auto &n = objOr(&x->native), &r = objOr(&x->reference);
    Array premises, guarantees, provenance;
    for (const auto &p : strings(n.get("trusted_premises"))) {
      premises.push_back(under + p);
      if (p.find("[inherited via the direct call of") != std::string::npos) provenance.push_back(under + p);
    }
    for (const auto &g : strings(n.get("ensures"))) guarantees.push_back(under + g);
    outAlts.push_back(Object{
        {"condition", isNull ? "null" : "non-null"},
        {"native_receipt_sha256", sha(*readText(str(*x->request, "native_receipt")))},
        {"reference_receipt_sha256", sha(*readText(str(*x->request, "reference_receipt")))},
        {"effective_contracts_sha256", str(n, "effective_contracts_sha256")},
        {"graph_sha256", str(n, "graph_sha256")},
        {"kernel_graph_sha256", str(n, "kernel_graph_sha256")},
        {"status", Object{{"native", str(n, "status")}, {"reference", str(r, "status")},
                          {"lean", str(objOr(r.get("witness")), "verdict")}}},
        {"premises", std::move(premises)},
        {"guarantees", std::move(guarantees)},
        {"provenance", std::move(provenance)}});
  }
  return Object{
      {"schema", "crust.alternatives.v1"},
      {"function", Object{{"name", function}, {"linkage", str(*loaded[0].row, "linkage")}, {"unit_sha256", unit},
                          {"compiler", na.get("compiler") ? *na.get("compiler") : Value(nullptr)},
                          {"profile", na.get("profile") ? *na.get("profile") : Value(nullptr)}}},
      {"condition", Object{{"member", member}, {"designates", str(ca, "designates")}, {"accessor", str(ca, "accessor")},
                           {"formal", formal},
                           {"point", Object{{"declaration_line", point.declaration}, {"test_line", point.test}}},
                           {"partition", Array{"null", "non-null"}}}},
      {"alternatives", std::move(outAlts)},
      {"coverage", "exhaustive over the branch conditions: the entry value of " + formal + "->" + member +
                       " is null or non-null"},
      {"premises_discharged", false},
      {"verdict", "verified_under_conditional_premises"}};
}
}  // namespace

int combineCommand(int argc, char **argv) {
  if (argc < 3) {
    llvm::errs() << "usage: crust combine REQUEST [--check COMBINED...]\n";
    return 2;
  }
  std::string combined;
  try {
    const Value request = loadJson(argv[2]);
    combined = canonical(combine(argv[0], objOr(&request)));
  } catch (const Refused &refusal) {
    llvm::outs() << canonical(Object{{"refused", refusal.what()}});
    return 1;
  }
  if (argc == 3) {
    llvm::outs() << combined;
    return 0;
  }
  if (std::string(argv[3]) != "--check") {
    llvm::errs() << "usage: crust combine REQUEST [--check COMBINED...]\n";
    return 2;
  }
  Array results;
  bool all = true;
  for (int i = 4; i < argc; ++i) {
    std::string supplied;
    if (const auto text = readText(argv[i])) {
      if (auto parsed = llvm::json::parse(*text)) {
        supplied = canonical(*parsed);
      } else {
        llvm::consumeError(parsed.takeError());
      }
    }
    const bool matches = supplied == combined;
    all = all && matches;
    results.push_back(Object{{"file", llvm::sys::path::filename(argv[i]).str()}, {"matches", matches}});
  }
  llvm::outs() << canonical(Object{{"checked", std::move(results)}});
  return all ? 0 : 1;
}
}  // namespace crust::frontend
