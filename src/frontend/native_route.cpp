// Native configured verification route (N2): `crust verify`, `crust compose` and (L1) `crust closure`.
//
// The ordinary configured verification of an allocator-instance provider, an
// exported-record construction (factory) or a consumed-record provider, entirely
// in process: no Python, no Lean and no external compiler process.
//
//   * configuration: the pinned flag whitelist of the qualified route, a fixed
//     environment, configured include and system directories;
//   * the compiler is the linked Clang; its identity (version, loaded libraries,
//     builtin headers, effective triple) is established and must equal the
//     identity recorded when this executable was built;
//   * every file the compiler reads is snapshotted once and hashed (dependency
//     identities); the production-token digest compares preprocessing with and
//     without CRUST_ANALYSIS;
//   * admission and configured lowering run the very `Audit` consumer of the
//     audit plugin (src/admission/audit_consumer.hpp), with the plugin's options;
//   * the lowered graph is re-read from its serialized form and checked by the
//     linked kernel, as the qualified route checks it with crust-ir.
//
// Independent native source correspondence (N3) runs before the kernel. Lean replay
// is not performed. A successful result is `native_verified` (activated after N4):
// issued only when every required verification phase is recorded as completed in
// the receipt's phase ledger, and never implying a per-invocation Lean replay.
#define CRUST_CONFIGURED_LOWER 1
#include "../admission/audit_consumer.hpp"
#include "native_route.hpp"
#include "../correspondence/correspondence.hpp"
#include "clang/Basic/Version.h"
#include "clang/Driver/Compilation.h"
#include "clang/Driver/Driver.h"
#include "clang/Driver/ToolChain.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Frontend/FrontendActions.h"
#include "clang/Frontend/TextDiagnosticPrinter.h"
#include "clang/Frontend/Utils.h"
#include "clang/Lex/PPCallbacks.h"
#include "clang/Tooling/Tooling.h"
#include "../kernel/reader.hpp"
#include "l0.hpp"
#include "l1.hpp"
#include "components.hpp"
#include "llvm/ADT/ScopeExit.h"
#include "llvm/Support/Chrono.h"
#include "llvm/Support/FormatVariadic.h"
#include "llvm/Support/Path.h"
#include "llvm/Support/Program.h"
#include "llvm/TargetParser/Host.h"
#include <chrono>
#include <dlfcn.h>
#ifdef __APPLE__
#include <CommonCrypto/CommonDigest.h>
#endif
#include <regex>
#include <set>
#include <sstream>
#include <unistd.h>

extern char **environ;

namespace {
using namespace clang;

const char expectedClangCpp[] = "crust-expected-clang-cpp:" CRUST_EXPECTED_CLANG_CPP_SHA256;
const char expectedLLVM[] = "crust-expected-llvm:" CRUST_EXPECTED_LLVM_SHA256;
const char expectedBuiltins[] = "crust-expected-builtins:" CRUST_EXPECTED_BUILTIN_SHA256;

// A refusal: no judgment was reached. `failure` is "configuration",
// "infrastructure" or "internal"; empty for an admission refusal (unsupported
// source or contract), as in the qualified route.
struct Refusal {
  std::string message, failure;
};

// M1: the direct callee's premises, each discharged (a fixed reason) or propagated (instantiated, with provenance)
// into the caller's premises; any other premise refuses the call. The one classification the route applies, also
// run alone by `crust classify-premises` (qualification).
std::optional<Refusal> classifyCalleePremises(const std::vector<std::string> &rows, const std::set<std::string> &callerRows,
                                              const std::string &function, int64_t id, int64_t level,
                                              llvm::json::Array &premiseRecord, std::vector<std::string> &inherited,
                                              bool nullable = false) {
  const std::string marker = "=crust.entry.";
  for (const auto &row : rows) {
    const auto at = row.find(marker);
    std::string disposition = "discharged", reason;
    if (at == std::string::npos) {
      if (callerRows.count(row)) reason = "subsumed: identical caller premise";
      else if (row.find("=crust.provider.byte_source.") != std::string::npos ||
               row.find("=crust.provider.size:") != std::string::npos) {
        // a callee input premise (its formal's region or size), for the call's argument: propagated
        disposition = "propagated";
        reason = row + " [inherited via the direct call of " + function + " (target " + std::to_string(id) +
                 ") at access-path level " + std::to_string(level) + "; a callee input premise, for the call's argument]";
      } else
        return Refusal{"an unaccounted-for premise of direct callee " + function + ": " + row.substr(0, 120), ""};
    } else {
      const std::string rest = row.substr(at + marker.size());
      const std::string key = rest.substr(0, rest.find(' '));
      const char cls = key.empty() ? '?' : key[0];
      const std::string num = key.size() > 1 ? key.substr(1) : std::string();
      const bool numeric = !num.empty() && num.size() < 9 && std::all_of(num.begin(), num.end(), ::isdigit);
      if (cls == 'E' && numeric && std::stoi(num) >= 1 && std::stoi(num) <= 12) {
        const int e = std::stoi(num);
        reason = e == 11 || e == 12 ? "admission: interfaceClosure"
               : e == 8 || e == 9 ? "admission: closureAt"
                                  : "admission: entryMatchesEntry, closureAt, permissionOk";
        // M1.2: a nullable-entry callee's record premises hold in its live alternative only
        if (nullable) reason += "; live receiver only (the null alternative premises no record)";
      } else if (cls == 'P' && numeric) reason = "composition: P" + std::to_string(std::stoi(num) + level);
      else if (key == "I1") reason = "identity: caller I1";
      else if (key == "N1") reason = "subsumed: caller N1";
      else if (key == "T1") reason = "subsumed: caller T1";
      else if ((cls == 'W' || cls == 'C') && numeric) {
        disposition = "propagated";
        const std::string instantiated = std::string(1, cls) + std::to_string(std::stoi(num) + level);
        reason = row + " [inherited via the direct call of " + function + " (target " + std::to_string(id) +
                 ") at access-path level " + std::to_string(level) + "; instantiated key " + instantiated + "]";
      } else
        return Refusal{"an unaccounted-for premise of direct callee " + function + ": " + key, ""};
    }
    if (disposition == "propagated") inherited.push_back(reason);
    premiseRecord.push_back(llvm::json::Object{{"premise", row}, {"disposition", disposition},
                                               {"reason", disposition == "propagated" ? std::string("propagated") : reason}});
  }
  return std::nullopt;
}

std::string hex(llvm::ArrayRef<uint8_t> digest) { return llvm::toHex(digest, true); }
std::string sha(llvm::StringRef bytes) { return hex(llvm::SHA256::hash(llvm::arrayRefFromStringRef(bytes))); }

std::optional<std::string> readFile(const std::string &path, size_t limit) {
  std::ifstream in(path, std::ios::binary);
  if (!in) return std::nullopt;
  std::string data;
  std::vector<char> buffer(1 << 16);
  while (in) {
    in.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
    data.append(buffer.data(), static_cast<size_t>(in.gcount()));
    if (data.size() > limit) return std::nullopt;
  }
  if (in.bad()) return std::nullopt;
  return data;
}

// The SHA-256 of a file, streamed (the linked compiler libraries are large).
std::optional<std::string> fileDigest(const std::string &path) {
  std::ifstream in(path, std::ios::binary);
  if (!in) return std::nullopt;
  std::vector<char> buffer(1 << 20);
#ifdef __APPLE__
  CC_SHA256_CTX context;
  CC_SHA256_Init(&context);
  while (in) {
    in.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
    CC_SHA256_Update(&context, buffer.data(), static_cast<CC_LONG>(in.gcount()));
  }
  if (in.bad()) return std::nullopt;
  std::array<uint8_t, CC_SHA256_DIGEST_LENGTH> digest;
  CC_SHA256_Final(digest.data(), &context);
  return hex(digest);
#else
  llvm::SHA256 hasher;
  while (in) {
    in.read(buffer.data(), static_cast<std::streamsize>(buffer.size()));
    hasher.update(llvm::ArrayRef<uint8_t>(reinterpret_cast<const uint8_t *>(buffer.data()), static_cast<size_t>(in.gcount())));
  }
  if (in.bad()) return std::nullopt;
  return hex(hasher.final());
#endif
}

std::optional<std::string> realPath(const std::string &path) {
  llvm::SmallString<256> out;
  if (llvm::sys::fs::real_path(path, out)) return std::nullopt;
  return std::string(out);
}

// ------------------------------------------------------------ configuration

// The qualified route's `configuration_flags` (src/admission/translation.py).
std::optional<Refusal> configurationFlags(const std::vector<std::string> &defines, const std::optional<std::string> &target,
                                          const std::vector<std::string> &flags, const std::string &nativeTarget,
                                          std::vector<std::string> &options) {
  if (target && *target != nativeTarget) return Refusal{"only the pinned driver's native target is admitted", "configuration"};
  std::set<std::string> kinds;
  static const std::regex cpu("-mcpu=[a-z][a-z0-9-]{0,40}");
  for (const auto &flag : flags) {
    std::string kind;
    if (flag == "-fsigned-char" || flag == "-funsigned-char") kind = "plain-char";
    else if ((nativeTarget.rfind("arm64-", 0) == 0 || nativeTarget.rfind("aarch64-", 0) == 0) &&
             std::regex_match(flag, cpu) && flag != "-mcpu=native")
      kind = "cpu";
    else return Refusal{"unsupported compilation flag: " + flag, "configuration"};
    if (!kinds.insert(kind).second) return Refusal{"conflicting compilation flags for " + kind, "configuration"};
  }
  if (target) options.push_back("--target=" + nativeTarget);
  static const std::regex macro(R"([A-Za-z][A-Za-z0-9_]*(?:=(?:0|[1-9][0-9]{0,8}|"[A-Za-z0-9._/-]{0,128}"))?)");
  std::set<std::string> names;
  for (const auto &definition : defines) {
    const bool sdkFeature = nativeTarget.find("-apple-") != std::string::npos &&
                            (definition == "_DARWIN_C_SOURCE" || definition == "_FILE_OFFSET_BITS=64");
    if (!sdkFeature && !std::regex_match(definition, macro))
      return Refusal{"unsupported configuration macro: " + definition, "configuration"};
    const auto name = definition.substr(0, definition.find('='));
    if (name.rfind("CR_", 0) == 0 || name.rfind("CRUST_", 0) == 0 || !names.insert(name).second)
      return Refusal{"reserved or repeated configuration macro: " + name, "configuration"};
    options.push_back("-D" + definition);
  }
  options.insert(options.end(), flags.begin(), flags.end());
  return std::nullopt;
}

// ---------------------------------------------------------------- contracts

// Numbers in a contract must be integers: the qualified route's checks are typed
// (`type(x) is int`), and a fractional or exponent literal never satisfies them.
bool integralNumbersOnly(llvm::StringRef text) {
  bool inString = false, escaped = false;
  for (size_t i = 0; i < text.size(); ++i) {
    const char c = text[i];
    if (inString) {
      if (escaped) escaped = false;
      else if (c == '\\') escaped = true;
      else if (c == '"') inString = false;
      continue;
    }
    if (c == '"') {
      inString = true;
    } else if (c == '-' || (c >= '0' && c <= '9')) {
      // A number token: digits only (a fraction or an exponent is refused).
      size_t j = i + 1;
      while (j < text.size() && (std::isdigit(static_cast<unsigned char>(text[j])) || text[j] == '.' ||
                                 text[j] == 'e' || text[j] == 'E' || text[j] == '+' || text[j] == '-'))
        ++j;
      if (text.substr(i, j - i).find_first_of(".eE") != llvm::StringRef::npos) return false;
      i = j - 1;
    }
  }
  return true;
}

bool isInt(const llvm::json::Value *v) { return v && v->kind() == llvm::json::Value::Number && v->getAsInteger(); }
bool isTrue(const llvm::json::Value *v) { return v && v->getAsBoolean() && *v->getAsBoolean(); }
std::set<std::string> keysOf(const llvm::json::Object &o) {
  std::set<std::string> out;
  for (const auto &kv : o) out.insert(kv.first.str());
  return out;
}
bool identifier(const llvm::json::Value *v) {
  static const std::regex name("[a-zA-Z_][a-zA-Z0-9_]*");
  auto s = v ? v->getAsString() : std::nullopt;
  return s && std::regex_match(s->str(), name);
}

// function_effects.entry_scalars_valid: symbolic scalar entry values (M2b).
bool entryScalarsValid(const llvm::json::Object &entry) {
  std::vector<std::string> scalars;
  if (const auto *v = entry.get("scalars")) {
    const auto *list = v->getAsArray();
    if (!list || list->empty()) return false;
    std::set<std::string> excluded;
    for (const char *k : {"first_member", "descriptor", "owned"})
      if (auto s = entry.getString(k)) excluded.insert(s->str());
    for (const auto &x : *list) {
      auto s = x.getAsString();
      if (!s || s->empty() || excluded.count(s->str()) ||
          std::find(scalars.begin(), scalars.end(), s->str()) != scalars.end()) return false;
      scalars.push_back(s->str());
    }
  }
  // M4: `exit_relations` has the form of `relations`; `initialized` names a declared scalar.
  for (const char *key : {"relations", "exit_relations"})
  if (const auto *v = entry.get(key)) {
    const auto *list = v->getAsArray();
    if (!list || list->empty()) return false;
    const auto declared = [&](const llvm::json::Value *x) {
      auto s = x ? x->getAsString() : std::nullopt;
      return s && std::find(scalars.begin(), scalars.end(), s->str()) != scalars.end();
    };
    std::vector<llvm::json::Value> seen;
    for (const auto &r : *list) {
      const auto *o = r.getAsObject();
      if (!o) return false;
      const auto keys = keysOf(*o);
      if (keys != std::set<std::string>{"le"} && keys != std::set<std::string>{"le", "if_positive"}) return false;
      const auto *le = o->getArray("le");
      if (!le || le->size() != 2 || !declared(&(*le)[0]) || !declared(&(*le)[1]) || (*le)[0] == (*le)[1] ||
          (o->get("if_positive") && !declared(o->get("if_positive"))) ||
          std::find(seen.begin(), seen.end(), r) != seen.end()) return false;
      seen.push_back(r);
    }
  }
  if (const auto *v = entry.get("initialized")) {
    const auto s = v->getAsString();
    if (!s || std::find(scalars.begin(), scalars.end(), s->str()) == scalars.end()) return false;
  }
  // L3c (function_effects.entry_scalars_valid): {"slots": {FIELD: PROVIDER}}, distinct non-negative ids.
  if (const auto *v = entry.get("interface")) {
    const auto *iface = v->getAsObject();
    const auto *slots = iface ? iface->getObject("slots") : nullptr;
    auto keys = iface ? keysOf(*iface) : std::set<std::string>{};
    keys.erase("providers");
    if (iface && iface->get("factory")) {  // L3d: the exporting factory (imported provenance)
      static const std::regex factory("[A-Za-z_]\\w*");
      const auto f = iface->getString("factory");
      if (!f || !std::regex_match(f->str(), factory)) return false;
      keys.erase("factory");
    }
    if (!iface || keys != std::set<std::string>{"slots"} || !slots || slots->empty()) return false;
    std::set<int64_t> ids;
    for (const auto &kv : *slots) {
      const auto id = kv.second.getAsInteger();
      if (kv.first.str().empty() || !isInt(&kv.second) || !id || *id < 0 || !ids.insert(*id).second) return false;
    }
    // Each dispatched provider pinned to its exact qualified evidence (function_effects.entry_scalars_valid).
    if (const auto *v = iface->get("providers")) {
      const auto *pins = v->getAsArray();
      if (!pins) return false;
      static const std::regex hex("[0-9a-f]{64}"), name("[A-Za-z_]\\w*");
      std::set<int64_t> pinned;
      for (const auto &p : *pins) {
        const auto *q = p.getAsObject();
        if (!q || keysOf(*q) != std::set<std::string>{"id", "function", "linkage", "source_sha256", "graph_sha256",
                                                      "contract_sha256"})
          return false;
        const auto id = q->getInteger("id");
        const auto f = q->getString("function"), l = q->getString("linkage"), s = q->getString("source_sha256"),
                   g = q->getString("graph_sha256"), c = q->getString("contract_sha256");
        if (!isInt(q->get("id")) || !id || !ids.count(*id) || !pinned.insert(*id).second || !f || !l || !s || !g ||
            !std::regex_match(f->str(), name) || (*l != "internal" && *l != "external") ||
            !std::regex_match(s->str(), hex) || !std::regex_match(g->str(), hex) || !c ||
            !std::regex_match(c->str(), hex))
          return false;
      }
    }
  }
  // L3d (function_effects.entry_scalars_valid): a receiver reached by a stable read-only access path.
  if (const auto *v = entry.get("path")) {
    const auto *path = v->getAsObject();
    const auto *steps = path ? path->getArray("steps") : nullptr;
    if (!path || keysOf(*path) != std::set<std::string>{"steps", "nullable"} || !path->getBoolean("nullable") ||
        !steps || steps->empty() || steps->size() > 8)
      return false;
    static const std::regex name("[A-Za-z_]\\w*");
    for (size_t k = 0; k < steps->size(); ++k) {
      const auto *x = (*steps)[k].getAsObject();
      auto keys = x ? keysOf(*x) : std::set<std::string>{};
      const auto m = x ? x->getString("member") : std::nullopt;
      const auto d = x ? x->getString("designates") : std::nullopt;
      if (x && x->get("designates")) {
        if (!d || !std::regex_match(d->str(), name) || k + 1 == steps->size()) return false;
        keys.erase("designates");
      }
      if (x && x->get("accessor")) {  // S1-B: a bound accessor reads a designated step only
        const auto a = x->getString("accessor");
        if (!a || !d || !std::regex_match(a->str(), name)) return false;
        keys.erase("accessor");
      }
      if (x && x->get("within")) {  // E2: embedded struct members leading to the step's pointer member
        const auto *w = x->getArray("within");
        if (!w || w->size() != 1) return false;  // one nesting level (configured offsetof designators)
        for (const auto &n : *w)
          if (!n.getAsString() || !std::regex_match(n.getAsString()->str(), name)) return false;
        keys.erase("within");
      }
      if (keys != std::set<std::string>{"member"} || !m || !std::regex_match(m->str(), name)) return false;
    }
    // E2: declared member writes on path objects (`level` below the path's length), and value formals.
    if (const auto *v = entry.get("accesses")) {
      const auto *list = v->getAsArray();
      if (!list || list->empty() || list->size() > 16) return false;
      std::set<std::string> seen;
      for (const auto &item : *list) {
        const auto *x = item.getAsObject();
        auto keys = x ? keysOf(*x) : std::set<std::string>{};
        const auto level = x ? x->getInteger("level") : std::nullopt;
        const auto m = x ? x->getString("member") : std::nullopt;
        std::string spelled;
        if (x && x->get("within")) {
          const auto *w = x->getArray("within");
          if (!w || w->size() != 1) return false;  // one nesting level (configured offsetof designators)
          for (const auto &n : *w) {
            if (!n.getAsString() || !std::regex_match(n.getAsString()->str(), name)) return false;
            spelled += n.getAsString()->str() + ".";
          }
          keys.erase("within");
        }
        if (keys != std::set<std::string>{"level", "member", "access"} || !isInt(x->get("level")) || !level ||
            *level < 0 || static_cast<size_t>(*level) >= steps->size() || !m || !std::regex_match(m->str(), name) ||
            (x->getString("access") != llvm::StringRef("write") && x->getString("access") != llvm::StringRef("read")) ||
            !seen.insert(std::to_string(*level) + ":" + spelled + m->str()).second)
          return false;
      }
    }
    // S2: imported read-only calls of a path object (by its level), each named once.
    if (const auto *v = entry.get("imports")) {
      const auto *list = v->getAsArray();
      if (!list || list->empty() || list->size() > 4) return false;
      std::set<std::string> names;
      for (const auto &item : *list) {
        const auto *x = item.getAsObject();
        const auto f = x ? x->getString("function") : std::nullopt;
        const auto level = x ? x->getInteger("argument") : std::nullopt;
        if (!x || keysOf(*x) != std::set<std::string>{"function", "argument"} || !f ||
            !std::regex_match(f->str(), name) || !isInt(x->get("argument")) || !level || *level < 0 ||
            static_cast<size_t>(*level) >= steps->size() || !names.insert(f->str()).second)
          return false;
      }
    }
  } else if (entry.get("accesses") || entry.get("imports") || entry.get("condition")) return false;
  // S1-C (function_effects.entry_scalars_valid): an entry condition: the null state of a `void *` member of formal
  // 0's object, read through a bound accessor and designating a record.
  if (const auto *v = entry.get("condition")) {
    const auto *x = v->getAsObject();
    if (!x || keysOf(*x) != std::set<std::string>{"member", "designates", "accessor", "null"} ||
        !x->getBoolean("null"))
      return false;
    for (const char *k : {"member", "designates", "accessor"}) {
      const auto s = x->getString(k);
      if (!s || !std::regex_match(s->str(), std::regex("[A-Za-z_]\\w*"))) return false;
    }
  }
  // M1 (function_effects.entry_scalars_valid): direct calls of qualified providers: pinned identity, a target id
  // distinct from every other, the access-path level of the call's first argument.
  if (const auto *v = entry.get("calls")) {
    const auto *list = v->getAsArray();
    const auto *path = entry.getObject("path");
    const auto *steps = path ? path->getArray("steps") : nullptr;
    if (!list || list->empty() || list->size() > 16 || !steps) return false;
    static const std::regex fname("[A-Za-z_]\\w*"), hex("[0-9a-f]{64}");
    std::set<int64_t> ids;
    std::set<int64_t> interfaceIds;
    if (const auto *iface = entry.getObject("interface"))
      if (const auto *pins = iface->getArray("providers"))
        for (const auto &p : *pins)
          if (const auto *q = p.getAsObject(); q && q->getInteger("id")) interfaceIds.insert(*q->getInteger("id"));
    for (const auto &item : *list) {
      const auto *x = item.getAsObject();
      auto pinKeys = x ? keysOf(*x) : std::set<std::string>{};
      // M1.2 (function_effects): an optional `nullable` (true only): the pinned callee is a nullable-entry provider
      if (pinKeys.erase("nullable") && x->getBoolean("nullable") != std::optional<bool>(true)) return false;
      if (!x || pinKeys != std::set<std::string>{"id", "function", "linkage", "source_sha256", "graph_sha256",
                                                 "contract_sha256", "argument"})
        return false;
      const auto id = x->getInteger("id"), level = x->getInteger("argument");
      const auto f = x->getString("function"), l = x->getString("linkage");
      if (!isInt(x->get("id")) || !id || *id < 0 || !isInt(x->get("argument")) || !level || *level < 0 ||
          static_cast<size_t>(*level) > steps->size() || !f || !std::regex_match(f->str(), fname) || !l ||
          (*l != "internal" && *l != "external") || !ids.insert(*id).second || interfaceIds.count(*id))
        return false;
      for (const char *k : {"source_sha256", "graph_sha256", "contract_sha256"})
        if (!x->getString(k) || !std::regex_match(x->getString(k)->str(), hex)) return false;
    }
  }
  if (const auto *v = entry.get("values")) {
    const auto *list = v->getAsArray();
    if (!list || list->empty() || !entry.get("accesses")) return false;
    std::set<int64_t> seen;
    for (const auto &n : *list)
      if (!isInt(&n) || !n.getAsInteger() || *n.getAsInteger() < 1 || !seen.insert(*n.getAsInteger()).second) return false;
  }
  return true;
}

// A port of `function_effects.normalize` (src/contracts/function_effects.py):
// standalone permission/result clauses become the existing checked effects.
std::optional<Refusal> normalize(const llvm::json::Value &row, llvm::json::Value &out, crust::components::Contract &loan) {
  auto fail = [](const char *message) { return Refusal{message, ""}; };
  const auto *o = row.getAsObject();
  if (!o || !o->get("permissions")) { out = row; return std::nullopt; }
  auto keys = keysOf(*o);
  keys.erase("entry");
  keys.erase("inputs");
  if (keys != std::set<std::string>{"function", "linkage", "evidence", "permissions", "effects", "result"} ||
      (o->get("inputs") && !o->get("entry")))
    return fail("unsupported standalone contract clause");
  const auto *premises = o->get("permissions"), *effects = o->get("effects"), *result = o->get("result");
  llvm::json::Object base{{"function", *o->get("function")}, {"linkage", *o->get("linkage")}, {"evidence", *o->get("evidence")}};
  const auto evidenceDefinition = o->getString("evidence") && *o->getString("evidence") == "definition";
  if (const auto *entryValue = o->get("entry")) {
    const auto *suppliedEntry = entryValue->getAsObject();
    // Empty ownership is an explicit cardinality. A missing child clause on a
    // legacy row is still an error. Reconstruct the complete supported product.
    if (suppliedEntry && suppliedEntry->getArray("owned")) {
      using namespace llvm::json;
      const auto *rights = premises->getAsArray();
      const auto *right = rights && rights->size()==1 ? rights->front().getAsObject() : nullptr;
      const auto *ret = result->getAsObject();
      if (!right || !ret || !right->getString("permission") || !suppliedEntry->getString("container") ||
          !o->getString("function")) return fail("component signature");
      loan.function = o->getString("function")->str();
      loan.mode = right->getString("permission")->str();
      loan.record = suppliedEntry->getString("container")->str();
      if (!suppliedEntry->getArray("owned")->empty()) {
        auto list=effects->getAsArray();
        const auto *q=list && list->size()==2 ? list->front().getAsObject() : nullptr;
        auto provider=q ? q->get("provider") : nullptr;
        auto providerEntry=provider && provider->getAsObject() ? provider->getAsObject()->getObject("entry") : nullptr;
        if (!providerEntry || !providerEntry->getArray("owned") || !providerEntry->getArray("owned")->empty())
          return fail("expected childless provider");
        Value projection=nullptr;
        crust::components::Contract nested;
        if (normalize(*provider,projection,nested) || nested.type!="u64" || nested.function==loan.function)
          return fail("projected provider identity or type");
        auto text=[](const Object& obj,const char *name) {return obj.getString(name).value_or("").str();};
        loan.config=text(*q,"read");
        loan.descriptor=text(*suppliedEntry,"descriptor");
        loan.length=text(*suppliedEntry,"length");
        loan.capacity=text(*suppliedEntry,"capacity");
        loan.child=suppliedEntry->getArray("owned")->front().getAsString().value_or("").str();
        std::set<std::string> fields{loan.config,loan.descriptor,loan.length,loan.capacity,loan.child};
        if (fields.size()!=5 || fields.count("")) return fail("growth member identity");
        loan.query=nested.function;
        loan.configRecord=nested.record;
        loan.member=nested.member;
        loan.type="i32";
        loan.fallback=nested.fallback;
        Object state{{"designation","direct"},{"container",loan.record},{"owned",Array{loan.child}},
          {"descriptor",loan.descriptor},{"length",loan.length},{"capacity",loan.capacity},
          {"requires",Array{"live","aligned","exclusive","stable","separate","initialized-sizes",
            "null-empty-or-unique-live","nonnegative-extent","initialized-prefix","valid-allocator","R5"}}};
        Object query{{"when","query-reached"},{"read",loan.config},{"provider",std::move(projection)},
          {"requires",Array{"initialized-projection","live","aligned","stable","compatible","shared","initialized-u64"}}};
        const auto *external=list->back().getAsObject();
        auto *pins=external ? external->getObject("headers") : nullptr;
        if (!pins || pins->size()!=2) return fail("expected allocator and configuration pins");
        loan.resize=text(*external,"resize");
        loan.allocator=text(*external,"allocator");
        static const std::regex symbol("[A-Za-z_][A-Za-z0-9_]*");
        static const std::regex suffix("[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\\.h");
        static const std::regex digest("[0-9a-f]{64}");
        if (!std::regex_match(loan.resize,symbol) || !std::regex_match(loan.allocator,symbol) ||
            loan.resize==loan.function || loan.resize==loan.query) return fail("invalid external role");
        Object headers;
        for (const auto& pin : *pins) {
          auto path=pin.first.str(), hash=pin.second.getAsString().value_or("").str();
          if (!std::regex_match(path,suffix) || path.find("..")!=std::string::npos ||
              !std::regex_match(hash,digest)) return fail("allocator header identity");
          loan.headers.emplace(path,hash);
          headers[path]=hash;
        }
        Object allocator{{"resize",loan.resize},{"allocator",loan.allocator},{"headers",std::move(headers)}};
        Object post{{"type","i32"},{"success","zero-monotone-enough-fresh-on-growth"},
                    {"failure","minus-one-preserve-owner-capacity"},{"both","identity-length-content"}};
        Value expected=Object{{"function",loan.function},{"linkage","internal"},{"evidence","definition"},
          {"permissions",Array{Object{{"parameter",0},{"permission","exclusive"}}}},
          {"entry",std::move(state)},{"inputs",Array{Object{{"parameter",1},{"type","u64"}}}},
          {"effects",Array{std::move(query),std::move(allocator)}},{"result",std::move(post)}};
        if (loan.mode!="exclusive" || loan.query.empty() || row!=expected)
          return fail("incompatible projected growth contract");
        out=row;
        return std::nullopt;
      }
      loan.type = "void";
      Object entry{{"designation","direct"},{"container",loan.record},{"owned",Array{}},
                   {"requires",Array{"live","aligned","stable","compatible"}}};
      Array ops;
      Object post{{"void",true}};
      if (auto t = ret->getString("type")) {
        const auto d = ret->getInteger("else");
        if (loan.mode!="shared" || (*t!="i32" && *t!="u64") || !d || *d<0 || *d>2147483647 ||
            !ret->getString("nonzero")) return fail("component selection");
        loan.type = t->str();
        loan.member = ret->getString("nonzero")->str();
        loan.fallback = static_cast<unsigned>(*d);
        entry["initialized"] = Object{{"member",loan.member},{"type",loan.type}};
        ops.push_back(Object{{"read",loan.member}});
        post = Object{{"type",loan.type},{"nonzero",loan.member},{"else",*d}};
      }
      entry["ensures"] = Array{"identity","unchanged"};
      const Value expected = Object{{"function",loan.function},{"linkage","internal"},{"evidence","definition"},
        {"permissions",Array{Object{{"parameter",0},{"permission",loan.mode}}}},
        {"entry",std::move(entry)},{"effects",std::move(ops)},{"result",std::move(post)}};
      if ((loan.mode!="shared" && loan.mode!="exclusive") || row!=expected)
        return fail("unsupported loan components");
      out = row;
      return std::nullopt;
    }
    // DC1/DC2 (function_effects.normalize): a direct record, the receiver the record itself; a borrowed receiver
    // only; no clause outside the formally covered subset (DirectRecord.lean).
    const bool direct = suppliedEntry && suppliedEntry->get("designation");
    llvm::json::Object strippedEntry;
    if (direct) {
      if (suppliedEntry->getString("designation") != llvm::StringRef("direct")) return fail("unsupported record designation");
      for (const char *k : {"first_member", "interface", "path", "accesses", "values", "imports", "calls", "condition"})
        if (suppliedEntry->get(k)) return fail("unsupported direct-record clause");
      const auto *P0 = premises ? premises->getAsArray() : nullptr;
      const auto *q0 = P0 && P0->size() == 1 ? (*P0)[0].getAsObject() : nullptr;
      const auto m0 = q0 ? q0->getString("permission") : std::nullopt;
      if (!m0 || (*m0 != "shared" && *m0 != "exclusive")) return fail("a direct record is a borrowed receiver only");
      for (const auto &kv : *suppliedEntry)
        if (kv.first != "designation" && kv.first != "predicate") strippedEntry[kv.first] = kv.second;
    }
    const auto *entry = direct ? &strippedEntry : suppliedEntry;
    const char *allNames[] = {"container", "first_member", "descriptor", "owned", "extent"};
    const char *directNames[] = {"container", "descriptor", "owned", "extent"};
    const char **names = direct ? directNames : allNames;
    const unsigned nameCount = direct ? 4u : 5u;
    auto entryKeys = entry ? keysOf(*entry) : std::set<std::string>{};
    entryKeys.erase("scalars");
    entryKeys.erase("relations");
    entryKeys.erase("exit_relations");
    entryKeys.erase("initialized");
    entryKeys.erase("interface");
    entryKeys.erase("path");
    entryKeys.erase("accesses");  // E2
    entryKeys.erase("values");
    entryKeys.erase("imports");  // S2
    entryKeys.erase("calls");  // M1
    entryKeys.erase("condition");  // S1-C
    std::set<std::string> required{"alignment", "nullable"};
    for (unsigned k = 0; k < nameCount; ++k) required.insert(names[k]);
    bool ok = entry && entryKeys == required &&
              (entry->get("scalars") || (!entry->get("relations") && !entry->get("exit_relations") &&
                                         !entry->get("initialized"))) &&
              entryScalarsValid(*entry);
    std::set<std::string> distinct;
    for (unsigned k = 0; ok && k < nameCount; ++k) {
      auto s = entry->getString(names[k]);
      ok = s && !s->empty();
      if (ok && k) distinct.insert(s->str());
    }
    const auto alignment = ok ? entry->getInteger("alignment") : std::nullopt;
    ok = ok && distinct.size() == nameCount - 1 && isInt(entry->get("alignment")) && alignment && *alignment > 0 &&
         *alignment <= 4096 && (*alignment & (*alignment - 1)) == 0 && entry->getBoolean("nullable").has_value();
    const llvm::json::Value voidResult = llvm::json::Object{{"void", true}};
    const llvm::json::Value scalarResult = llvm::json::Object{{"scalar", true}};
    ok = ok && result && (*result == voidResult || *result == scalarResult) && evidenceDefinition;
    // Provider signature (M2a): further formals, in signature order after the receiver, each a
    // `size` or a `byte_source`; only non-default parts are recorded (function_effects.py).
    llvm::json::Array inputs;
    if (const auto *in = o->get("inputs")) {
      const auto *list = in->getAsArray();
      ok = ok && list && !list->empty();
      std::set<int64_t> sizeOrdinals;
      for (size_t k = 0; ok && list && k < list->size(); ++k)
        if (const auto *x = (*list)[k].getAsObject(); x && x->getString("kind") == llvm::StringRef("size"))
          if (const auto n = x->getInteger("parameter")) sizeOrdinals.insert(*n);
      for (size_t k = 0; ok && k < list->size(); ++k) {
        const auto *x = (*list)[k].getAsObject();
        const auto kind = x ? x->getString("kind") : std::nullopt;
        // M5 (function_effects.SOURCE_PREMISES): a byte source's optional trusted caller premises.
        std::set<std::string> keys = x ? keysOf(*x) : std::set<std::string>{};
        const std::set<std::string> base{"parameter", "kind"};
        bool premisesOk = true;
        for (const auto &key : keys) {
          if (base.count(key)) continue;
          if (key == "region") {
            const auto *r = x->getObject("region");
            const auto len = r ? r->getInteger("length") : std::nullopt;
            premisesOk = premisesOk && r && keysOf(*r) == std::set<std::string>{"length"} && len &&
                         isInt(r->get("length")) && sizeOrdinals.count(*len);
          } else if (key == "disjoint" || key == "unshared") {
            premisesOk = premisesOk && x->getBoolean(key) == std::optional<bool>(true);
          } else premisesOk = false;
        }
        const bool hasPremises = keys.size() > 2;
        ok = x && keys.count("parameter") && keys.count("kind") && premisesOk && isInt(x->get("parameter")) &&
             x->getInteger("parameter") == static_cast<int64_t>(k + 1) && kind &&
             (*kind == "size" || *kind == "byte_source") && (!hasPremises || *kind == "byte_source");
        if (ok) {
          llvm::json::Object item{{"parameter", static_cast<int64_t>(k + 1)}, {"kind", *kind}};
          for (const char *key : {"region", "disjoint", "unshared"})
            if (const auto *v = x->get(key)) item[key] = *v;
          inputs.push_back(std::move(item));
        }
      }
    }
    // A borrowed receiver: the caller keeps ownership and lends the record, shared (reads
    // only) or exclusive; no effect on the receiver is consumed or produced.
    std::optional<std::string> lent;
    if (const auto *P = premises ? premises->getAsArray() : nullptr; P && P->size() == 1)
      if (const auto *q = (*P)[0].getAsObject())
        if (auto m = q->getString("permission"); m && (*m == "shared" || *m == "exclusive")) lent = m->str();
    if (lent) {
      const llvm::json::Value expectLoan = llvm::json::Array{llvm::json::Object{{"parameter", 0}, {"permission", *lent}}};
      const llvm::json::Value none = llvm::json::Array{};
      if (!ok || *premises != expectLoan || !effects || *effects != none)
        return fail("unsupported borrowed-receiver entry contract");
    } else {
      const llvm::json::Value expectPremises = llvm::json::Array{llvm::json::Object{{"parameter", 0}, {"permission", "owned"}}};
      const llvm::json::Value expectEffects = llvm::json::Array{llvm::json::Object{{"consume", 0}}};
      // M4: exit obligations are checked at a borrowed provider's returns only.
      ok = ok && premises && *premises == expectPremises && effects && *effects == expectEffects &&
           !entry->get("exit_relations") && !entry->get("initialized");
      if (!ok) return fail("unsupported consumed-record entry contract");
    }
    if (direct && !lent) return fail("a direct record is a borrowed receiver only");
    llvm::json::Object parameter{{"receiver", 0}};
    if (lent) parameter["mode"] = *lent;
    for (const auto &kv : *entry) parameter[kv.first] = kv.second;
    if (direct) parameter["designation"] = "direct";
    if (direct && suppliedEntry->get("predicate")) {
      auto predicate = suppliedEntry->getString("predicate");
      if (!predicate || predicate->empty() || predicate->size() > 512) return fail("invalid field predicate");
      parameter["predicate"] = *predicate;
    }
    if (!inputs.empty()) parameter["inputs"] = std::move(inputs);
    if (*result == scalarResult) parameter["result"] = "scalar";
    base["effect"] = lent ? "borrowed_record" : "consumed_record";
    base["parameter"] = std::move(parameter);
    out = std::move(base);
    return std::nullopt;
  }
  const auto *P = premises ? premises->getAsArray() : nullptr;
  const auto *E = effects ? effects->getAsArray() : nullptr;
  const auto *R = result ? result->getAsObject() : nullptr;
  if (!P || !E || !R) return fail("malformed standalone contract");
  std::vector<std::pair<int64_t, std::string>> modes;  // insertion order, as a Python dict
  auto mode = [&](int64_t i) -> std::optional<std::string> {
    for (const auto &[k, m] : modes) if (k == i) return m;
    return std::nullopt;
  };
  std::set<std::pair<int64_t, std::string>> ownedMembers;
  for (const auto &arg : *P) {
    const auto *a = arg.getAsObject();
    if (a && keysOf(*a) == std::set<std::string>{"parameter", "member", "permission"}) {
      const auto index = a->getInteger("parameter");
      if (!isInt(a->get("parameter")) || !index || *index < 0 || a->getString("permission") != llvm::StringRef("owned"))
        return fail("expected ownership premise on a receiver member");
      if (!identifier(a->get("member"))) return fail("invalid identifier");
      if (!ownedMembers.insert({*index, a->getString("member")->str()}).second) return fail("duplicate owned member premise");
      continue;
    }
    const auto index = a ? a->getInteger("parameter") : std::nullopt;
    const auto permission = a ? a->getString("permission") : std::nullopt;
    if (!a || keysOf(*a) != std::set<std::string>{"parameter", "permission"} || !isInt(a->get("parameter")) || !index ||
        *index < 0 || mode(*index) || !permission ||
        (*permission != "owned" && *permission != "shared" && *permission != "nullable_shared" && *permission != "exclusive"))
      return fail("invalid or repeated parameter permission");
    modes.push_back({*index, permission->str()});
  }
  std::vector<int64_t> exclusive;
  for (const auto &[i, m] : modes) if (m == "exclusive") exclusive.push_back(i);
  const auto resultKeys = keysOf(*R);
  if (!ownedMembers.empty()) {
    if (!(ownedMembers.size() == 1 && modes.size() == 1 && E->size() == 1 &&
          resultKeys == std::set<std::string>{"void"} && isTrue(R->get("void")) && evidenceDefinition))
      return fail("unsupported projected resource effects");
    const auto [receiver, member] = *ownedMembers.begin();
    if (exclusive != std::vector<int64_t>{receiver}) return fail("projected consumption requires exclusive receiver permission");
    const auto *effect = (*E)[0].getAsObject();
    const auto *consume = effect ? effect->getObject("consume") : nullptr;
    if (!effect || keysOf(*effect) != std::set<std::string>{"consume"} || !consume ||
        keysOf(*consume) != std::set<std::string>{"parameter", "member"} || !isInt(consume->get("parameter")) ||
        consume->getInteger("parameter") != receiver || consume->getString("member") != llvm::StringRef(member))
      return fail("consumed projection lacks matching owned member premise");
    base["effect"] = "scalar_function";
    base["parameter"] = llvm::json::Object{{"exclusive", receiver}, {"consume_member", member}, {"return", "void"}};
    out = std::move(base);
    return std::nullopt;
  }
  if (!exclusive.empty()) {
    const auto *effect = E->size() == 1 ? (*E)[0].getAsObject() : nullptr;
    const bool scalar = resultKeys == std::set<std::string>{"scalar"} && isTrue(R->get("scalar"));
    const bool isVoid = resultKeys == std::set<std::string>{"void"} && isTrue(R->get("void"));
    if (!(exclusive.size() == 1 && modes.size() == 1 && effect && keysOf(*effect) == std::set<std::string>{"write"} &&
          isInt(effect->get("write")) && effect->getInteger("write") == exclusive[0] && (scalar || isVoid) && evidenceDefinition))
      return fail("unsupported exclusive method effects");
    llvm::json::Object parameter{{"exclusive", exclusive[0]}};
    if (isVoid) parameter["return"] = "void";
    base["effect"] = "scalar_function";
    base["parameter"] = std::move(parameter);
    out = std::move(base);
    return std::nullopt;
  }
  std::vector<int64_t> consumed;
  for (const auto &op : *E) {
    const auto *e = op.getAsObject();
    const auto index = e ? e->getInteger("consume") : std::nullopt;
    if (!e || keysOf(*e) != std::set<std::string>{"consume"} || !isInt(e->get("consume")) || !index ||
        mode(*index) != std::optional<std::string>("owned") ||
        std::find(consumed.begin(), consumed.end(), *index) != consumed.end())
      return fail("consume requires a distinct owning premise");
    consumed.push_back(*index);
  }
  if (resultKeys == std::set<std::string>{"void"} && isTrue(R->get("void"))) {
    std::set<int64_t> owned, used(consumed.begin(), consumed.end());
    bool nullable = false;
    std::vector<int64_t> shared;
    for (const auto &[i, m] : modes) {
      if (m == "owned") owned.insert(i);
      if (m == "nullable_shared") nullable = true;
      if (m == "shared") shared.push_back(i);
    }
    if (consumed.empty() || used != owned || nullable) return fail("unsupported outgoing owner frame");
    if (!shared.empty() && !evidenceDefinition) return fail("unsupported external shared premise");
    llvm::json::Array consumes, shares;
    for (auto i : consumed) consumes.push_back(i);
    for (auto i : shared) shares.push_back(i);
    base["effect"] = "consume";
    if (shared.empty()) base["parameter"] = std::move(consumes);
    else base["parameter"] = llvm::json::Object{{"consume", std::move(consumes)}, {"shared", std::move(shares)}};
    out = std::move(base);
    return std::nullopt;
  }
  if (resultKeys == std::set<std::string>{"member_of", "member", "on_null"}) {
    const auto index = R->getInteger("member_of");
    if (!isInt(R->get("member_of")) || !index || modes.size() != 1 || modes[0].first != *index ||
        modes[0].second != "nullable_shared" || !E->empty() || !R->getString("member") || !isInt(R->get("on_null")))
      return fail("field result requires a nullable shared input and a preserved frame");
    base["effect"] = "inspect_shared";
    base["parameter"] = llvm::json::Object{{"source", *index}, {"member", *R->get("member")}, {"on_null", *R->get("on_null")}};
    out = std::move(base);
    return std::nullopt;
  }
  if (!E->empty() || !modes.empty() || resultKeys != std::set<std::string>{"scalar"} || !isTrue(R->get("scalar")))
    return fail("unsupported result or outgoing resource effect");
  base["effect"] = "scalar_function";
  base["parameter"] = llvm::json::Array{};
  out = std::move(base);
  return std::nullopt;
}

// ----------------------------------------------------------- compiler identity

// The module (executable or shared library) that defines `symbol`.
const void *loadedBase(const void *symbol) {
  Dl_info info;
  return dladdr(symbol, &info) ? info.dli_fbase : nullptr;
}
const void *selfBase();
std::string loadedPath(const void *symbol) {
  Dl_info info;
  if (!dladdr(symbol, &info)) return {};
#ifdef __linux__
  // glibc may name the main executable "" or argv[0]: use the kernel's record.
  if (info.dli_fbase && info.dli_fbase == selfBase()) return realPath("/proc/self/exe").value_or("");
#endif
  if (!info.dli_fname || !*info.dli_fname) return {};
  return realPath(info.dli_fname).value_or("");
}

// The digest of the builtin headers, computed as the build records it.
std::optional<std::string> builtinDigest(const std::string &resource) {
  std::vector<std::string> names;
  std::error_code ec;
  const std::string root = resource + "/include";
  for (llvm::sys::fs::recursive_directory_iterator it(root, ec), end; it != end && !ec; it.increment(ec)) {
    llvm::sys::fs::file_status status;
    if (llvm::sys::fs::status(it->path(), status) || !llvm::sys::fs::is_regular_file(status)) continue;
    names.push_back(it->path().substr(root.size() + 1));
  }
  if (ec) return std::nullopt;
  std::sort(names.begin(), names.end());
  std::string listing;
  for (const auto &name : names) {
    auto bytes = readFile(root + "/" + name, 64 * 1024 * 1024);
    if (!bytes) return std::nullopt;
    listing += name + ":" + sha(*bytes) + "\n";
  }
  return sha(listing);
}

std::optional<Refusal> compilerIdentity(llvm::json::Object &identity);
const void *selfBase() { return loadedBase(reinterpret_cast<const void *>(&compilerIdentity)); }

std::optional<Refusal> compilerIdentity(llvm::json::Object &identity) {
  const std::string version = getClangFullVersion();
  const auto clangCpp = loadedPath(reinterpret_cast<const void *>(&clang::getClangFullVersion));
  const auto llvmLib = loadedPath(reinterpret_cast<const void *>(&llvm::sys::getDefaultTargetTriple));
  const auto resource = realPath(CRUST_CLANG_RESOURCE_DIR);
  if (version.find("clang version " LLVM_VERSION_STRING) == std::string::npos || std::string(LLVM_VERSION_STRING) != "22.1.8")
    return Refusal{"the linked Clang is not the pinned 22.1.8: " + version, "infrastructure"};
  if (clangCpp.empty() || llvmLib.empty() || !resource)
    return Refusal{"the linked compiler libraries or its builtin headers cannot be located", "infrastructure"};
  // The recorded identity is read from the executable's data at run time, never
  // folded into the code by an optimizing build: a record that differs from the
  // one written at build time must be observed (and refused).
  auto recorded = [](const char *record, size_t prefix) {
    std::string out;
    for (const volatile char *p = record + prefix; *p; ++p) out.push_back(*p);
    return out;
  };
  const std::string expectClang = recorded(expectedClangCpp, std::strlen("crust-expected-clang-cpp:"));
  const std::string expectLLVM = recorded(expectedLLVM, std::strlen("crust-expected-llvm:"));
  const std::string expectBuiltins = recorded(expectedBuiltins, std::strlen("crust-expected-builtins:"));
  // LLVM is a shared library (its digest was recorded at build time), or, where
  // the distribution ships only component archives (the LLVM release archives
  // for Linux), linked statically: then the build records "static", and the
  // loaded LLVM must be this executable's own copy or the digested libclang-cpp.
  const bool staticLLVM = expectLLVM == "static";
  const auto llvmBase = loadedBase(reinterpret_cast<const void *>(&llvm::sys::getDefaultTargetTriple));
  const auto clangBase = loadedBase(reinterpret_cast<const void *>(&clang::getClangFullVersion));
  const bool inSelf = llvmBase && llvmBase == selfBase();
  if (staticLLVM && !inSelf && llvmBase != clangBase)
    return Refusal{"compiler identity differs from the identity recorded at build time: libllvm (statically linked at "
                   "build time, loaded from " + llvmLib + ")", "infrastructure"};
  const auto clangDigest = fileDigest(clangCpp);
  const auto llvmDigest = staticLLVM ? std::optional<std::string>("static") : fileDigest(llvmLib);
  auto builtins = builtinDigest(*resource);
  if (!clangDigest || !llvmDigest || !builtins)
    return Refusal{"the linked compiler libraries or builtin headers cannot be read", "infrastructure"};
  const auto clangSha = *clangDigest, llvmSha = *llvmDigest;
  identity = llvm::json::Object{
      {"compiler", "in-process Clang (libclang-cpp), no external compiler process"},
      {"clang_version", version},
      {"llvm_version", LLVM_VERSION_STRING},
      {"libclang_cpp", llvm::json::Object{{"path", clangCpp}, {"sha256", clangSha}}},
      {"libllvm", staticLLVM ? llvm::json::Object{{"path", llvmLib},
                                                  {"linkage", inSelf ? "static, in this executable"
                                                                              : "static, in libclang-cpp"}}
                             : llvm::json::Object{{"path", llvmLib}, {"sha256", llvmSha}}},
      {"resource_dir", *resource},
      {"builtin_headers_sha256", *builtins},
      {"build_provenance", CRUST_BUILD_PROVENANCE},
      {"linkage", "identity bound to the libraries and headers recorded when this executable was built"}};
  std::string differing;
  if (clangSha != expectClang) differing += " libclang-cpp";
  if (llvmSha != expectLLVM) differing += " libllvm";
  if (*builtins != expectBuiltins) differing += " builtin-headers";
  if (!differing.empty())
    return Refusal{"compiler identity differs from the identity recorded at build time:" + differing, "infrastructure"};
  return std::nullopt;
}

// The pinned driver's effective target triple, as `-print-effective-triple`.
std::optional<std::string> effectiveTriple(const std::vector<std::string> &profile) {
  DiagnosticOptions options;
  std::string ignored;
  llvm::raw_string_ostream sink(ignored);
  TextDiagnosticPrinter printer(sink, options);
  DiagnosticsEngine diags(new DiagnosticIDs(), options, &printer, false);
  driver::Driver driver("clang", llvm::sys::getDefaultTargetTriple(), diags);
  std::vector<const char *> argv{"clang"};
  for (const auto &a : profile) argv.push_back(a.c_str());
  // No input: the triple before any deployment-target resolution, which is what
  // `clang -print-effective-triple` reports.
  std::unique_ptr<driver::Compilation> compilation(driver.BuildCompilation(argv));
  // "no input files" is expected here; only the toolchain's triple is read.
  if (!compilation) return std::nullopt;
  return compilation->getDefaultToolChain().ComputeEffectiveClangTriple(compilation->getArgs());
}

// --------------------------------------------------------------- compilation

// Snapshot on first read: every file the compiler opens is admitted only inside
// the configured roots (the source itself, and `.h`, `.inc`, `.def` files under
// the include, builtin and system directories), read once, hashed, and served
// from memory thereafter, so every compilation sees the same bytes.
class SnapshotFileSystem : public llvm::vfs::ProxyFileSystem {
public:
  SnapshotFileSystem(std::string source, std::vector<std::string> roots)
      : ProxyFileSystem(llvm::vfs::getRealFileSystem()), source(std::move(source)), roots(std::move(roots)),
        memory(llvm::makeIntrusiveRefCnt<llvm::vfs::InMemoryFileSystem>()) {}
  std::map<std::string, std::string> digests;
  std::string refusal;

  // A probe unit (the derived-alignment constant probe): read from memory, never part of
  // the dependency digests; the headers it includes come from this same snapshot.
  void addProbe(const std::string &name, const std::string &text) {
    probes.insert(name);
    memory->addFile(name, 0, llvm::MemoryBuffer::getMemBufferCopy(text, name));
  }
  llvm::ErrorOr<llvm::vfs::Status> status(const llvm::Twine &path) override {
    const auto name = path.str();
    if (digests.count(name)) return memory->status(name);
    if (probes.count(name)) return ProxyFileSystem::status(path);  // the driver's existence check
    auto real = ProxyFileSystem::status(path);
    if (!real) return real;
    // Directories carry no content; only admitted files can be read.
    if (!real->isDirectory() && !admitted(name)) return std::errc::no_such_file_or_directory;
    return real;
  }
  llvm::ErrorOr<std::unique_ptr<llvm::vfs::File>> openFileForRead(const llvm::Twine &path) override {
    const auto name = path.str();
    if (probes.count(name)) return memory->openFileForRead(name);
    if (!digests.count(name)) {
      if (!admitted(name)) return std::errc::no_such_file_or_directory;
      auto bytes = readFile(name, 8u * 1024u * 1024u);
      if (!bytes || digests.size() >= 16384 || total + bytes->size() > 256u * 1024u * 1024u) {
        refusal = "translation snapshot exceeds admission budget or is unreadable";
        return std::errc::io_error;
      }
      total += bytes->size();
      digests[name] = sha(*bytes);
      memory->addFile(name, 0, llvm::MemoryBuffer::getMemBufferCopy(*bytes, name));
    }
    return memory->openFileForRead(name);
  }
  // The snapshot bytes of a file already read (never reopened from disk).
  std::optional<std::string> bytes(const std::string &name) {
    if (!digests.count(name)) return std::nullopt;
    auto buffer = memory->getBufferForFile(name);
    if (!buffer) return std::nullopt;
    return (*buffer)->getBuffer().str();
  }
  llvm::vfs::directory_iterator dir_begin(const llvm::Twine &, std::error_code &ec) override {
    ec = std::make_error_code(std::errc::permission_denied);
    return {};
  }

private:
  bool insideRoot(const std::string &path) const {
    const auto real = realPath(path);
    if (!real) return false;
    for (const auto &root : roots)
      if (llvm::StringRef(*real).starts_with(root + "/")) return true;
    return false;
  }
  bool admitted(const std::string &path) const {
    if (path == source) return true;
    const auto extension = llvm::sys::path::extension(path);
    return (extension == ".h" || extension == ".inc" || extension == ".def") && insideRoot(path);
  }
  std::string source;
  std::vector<std::string> roots;
  IntrusiveRefCntPtr<llvm::vfs::InMemoryFileSystem> memory;
  std::set<std::string> probes;
  size_t total = 0;
};

struct CompileResult {
  bool ok = false;
  std::string diagnostics;
  std::string triple;
};

// Runs one in-process compilation of `source` with `action` over the snapshot.
CompileResult compile(const std::vector<std::string> &args, std::unique_ptr<FrontendAction> action,
                      IntrusiveRefCntPtr<SnapshotFileSystem> fs) {
  CompileResult result;
  IntrusiveRefCntPtr<FileManager> files(new FileManager(FileSystemOptions(), fs));
  tooling::ToolInvocation invocation(args, std::move(action), files.get(), std::make_shared<PCHContainerOperations>());
  llvm::raw_string_ostream sink(result.diagnostics);
  DiagnosticOptions options;
  TextDiagnosticPrinter printer(sink, options);
  invocation.setDiagnosticConsumer(&printer);
  result.ok = invocation.run() && result.diagnostics.find("error:") == std::string::npos;
  sink.flush();
  return result;
}

// The Audit consumer of the audit plugin, with the plugin's options.
class AuditAction : public ASTFrontendAction {
public:
  AuditAction(std::string receipt, std::set<std::string> options, std::string *triple)
      : receipt(std::move(receipt)), options(std::move(options)), triple(triple) {}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &ci, llvm::StringRef) override {
    *triple = ci.getTarget().getTriple().str();
    return std::make_unique<Audit>(receipt, options, ci);
  }

private:
  std::string receipt;
  std::set<std::string> options;
  std::string *triple;
};

// --------------------------------------------------------- derived alignment
// Alignment derived from a public compile-time configuration constant: the native
// port of src/contracts/derived_alignment.py, with the same order and messages.

struct MacroDef {
  bool functionLike = false;
  std::vector<std::string> tokens;
};
using MacroTable = std::map<std::string, MacroDef>;

// Preprocesses the unit and keeps its macro table as it stands at the end.
class MacroTableAction : public PreprocessOnlyAction {
public:
  explicit MacroTableAction(MacroTable &out) : out(out) {}
  void EndSourceFileAction() override {
    auto &pp = getCompilerInstance().getPreprocessor();
    for (const auto &m : pp.macros()) {
      const auto *info = pp.getMacroInfo(m.first);
      if (!info) continue;
      MacroDef def;
      def.functionLike = info->isFunctionLike();
      for (const auto &t : info->tokens()) def.tokens.push_back(pp.getSpelling(t));
      out[m.first->getName().str()] = std::move(def);
    }
    PreprocessOnlyAction::EndSourceFileAction();
  }

private:
  MacroTable &out;
};

// The unit preprocessed without line markers (`-E -P`) and the files it enters (Clang's -M set):
// the inputs of the location-independent configuration identity (derived_alignment.configuration_identity).
class PreprocessedIdentityAction : public PreprocessorFrontendAction {
public:
  PreprocessedIdentityAction(std::string &text, std::set<std::string> &entered) : text(text), entered(entered) {}

protected:
  void ExecuteAction() override {
    auto &ci = getCompilerInstance();
    auto &pp = ci.getPreprocessor();
    // Clang's own dependency collection, as -M uses it (system headers included): entered files, files
    // skipped by include guards, and files probed by __has_include.
    struct Collect : DependencyCollector {
      bool needSystemDependencies() override { return true; }
    };
    auto collect = std::make_shared<Collect>();
    collect->attachToPreprocessor(pp);
    struct Gather : PPCallbacks {
      Gather(std::shared_ptr<Collect> c, std::set<std::string> &out) : c(std::move(c)), out(out) {}
      void EndOfMainFile() override {
        for (const auto &d : c->getDependencies()) out.insert(d);
      }
      std::shared_ptr<Collect> c;
      std::set<std::string> &out;
    };
    pp.addPPCallbacks(std::make_unique<Gather>(collect, entered));
    llvm::raw_string_ostream os(text);
    DoPrintPreprocessedInput(pp, &os, ci.getPreprocessorOutputOpts());
  }

private:
  std::string &text;
  std::set<std::string> &entered;
};

// derived_alignment.relative_path: `path` relative to the directory `base`, both absolute.
std::string relativePath(const std::string &path, const std::string &base) {
  auto parts = [](const std::string &x) {
    std::vector<std::string> out;
    for (auto piece : llvm::split(llvm::StringRef(x), '/'))
      if (!piece.empty()) out.push_back(piece.str());
    return out;
  };
  const auto p = parts(path), b = parts(base);
  size_t k = 0;
  while (k < p.size() && k < b.size() && p[k] == b[k]) ++k;
  std::string out;
  for (size_t i = k; i < b.size(); ++i) out += out.empty() ? ".." : "/..";
  for (size_t i = k; i < p.size(); ++i) out += (out.empty() ? "" : "/") + p[i];
  return out;
}

// The configured compiler's layout size of `struct crust_alignment_probe` in a probe unit.
class ConstantProbeAction : public ASTFrontendAction {
public:
  explicit ConstantProbeAction(std::optional<int64_t> &out) : out(out) {}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &, llvm::StringRef) override {
    struct Consumer : ASTConsumer {
      std::optional<int64_t> &out;
      explicit Consumer(std::optional<int64_t> &out) : out(out) {}
      void HandleTranslationUnit(ASTContext &ctx) override {
        for (const auto *d : ctx.getTranslationUnitDecl()->decls())
          if (const auto *r = llvm::dyn_cast<RecordDecl>(d))
            if (r->getName() == "crust_alignment_probe" && r->isCompleteDefinition() && !r->isInvalidDecl())
              out = ctx.getASTRecordLayout(r).getSize().getQuantity();
      }
    };
    return std::make_unique<Consumer>(out);
  }

private:
  std::optional<int64_t> &out;
};

std::optional<int64_t> integerLiteral(const std::string &token) {
  static const std::regex literal("(0[xX][0-9a-fA-F]+|0[0-7]*|[1-9][0-9]*)([uU]?[lL]{0,2}|[lL]{1,2}[uU])");
  std::smatch m;
  if (!std::regex_match(token, m, literal)) return std::nullopt;
  const std::string digits = m[1];
  const int base = digits.size() > 1 && (digits[1] == 'x' || digits[1] == 'X') ? 16 : digits.size() > 1 && digits[0] == '0' ? 8 : 10;
  if (digits.size() > 18) return std::nullopt;
  return static_cast<int64_t>(std::stoll(base == 16 ? digits.substr(2) : digits, nullptr, base));
}

bool balancedTokens(const std::vector<std::string> &t, size_t from, size_t to) {
  int level = 0;
  for (size_t k = from; k < to; ++k) {
    level += t[k] == "(";
    level -= t[k] == ")";
    if (level < 0) return false;
  }
  return level == 0;
}

// An object-like macro chain, through parentheses, to one integer literal.
std::optional<int64_t> evaluateMacro(const MacroTable &macros, const std::string &name, int depth = 0) {
  const auto it = macros.find(name);
  if (depth > 16 || it == macros.end() || it->second.functionLike) return std::nullopt;
  std::vector<std::string> tokens = it->second.tokens;
  while (tokens.size() >= 2 && tokens.front() == "(" && tokens.back() == ")" && balancedTokens(tokens, 1, tokens.size() - 1))
    tokens = std::vector<std::string>(tokens.begin() + 1, tokens.end() - 1);
  if (tokens.size() != 1) return std::nullopt;
  static const std::regex identifier("[A-Za-z_][A-Za-z0-9_]*");
  if (std::regex_match(tokens[0], identifier)) return evaluateMacro(macros, tokens[0], depth + 1);
  return integerLiteral(tokens[0]);
}

// A derived specification ({"derived": {...}}), checked exactly as derived_alignment.validate.
const llvm::json::Object *derivedSpec(const llvm::json::Value &alignment) {
  const auto *outer = alignment.getAsObject();
  if (!outer || outer->size() != 1 || !outer->getObject("derived")) return nullptr;
  const auto *spec = outer->getObject("derived");
  static const std::regex constant("[A-Za-z_][A-Za-z0-9_]*");
  static const std::regex header("[A-Za-z0-9_][A-Za-z0-9_.-]*(/[A-Za-z0-9_][A-Za-z0-9_.-]*)*\\.h");
  static const std::regex digest("[0-9a-f]{64}");
  const std::set<std::string> keys{"constant", "include", "configuration_header", "configuration_sha256", "target",
                                   "provenance"};
  std::set<std::string> present;
  for (const auto &kv : *spec) present.insert(kv.first.str());
  if (present != keys) return nullptr;
  auto str = [&](const char *k) { return spec->getString(k).value_or("").str(); };
  bool ok = spec->getString("constant") && std::regex_match(str("constant"), constant);
  for (const char *k : {"include", "configuration_header"})
    ok = ok && spec->getString(k) && std::regex_match(str(k), header) && str(k).find("..") == std::string::npos;
  ok = ok && spec->getString("configuration_sha256") && std::regex_match(str("configuration_sha256"), digest) &&
       spec->getString("target") && !str("target").empty();
  const auto *prov = spec->getObject("provenance");
  ok = ok && prov && prov->size() == 3;
  for (const char *k : {"library", "revision", "qualification"})
    ok = ok && prov && prov->getString(k) && !prov->getString(k)->empty();
  return ok ? spec : nullptr;
}

// A separate parse of the same snapshot under the same arguments, handed to the
// independent correspondence library.
class CorrespondenceAction : public ASTFrontendAction {
public:
  explicit CorrespondenceAction(std::function<void(ASTContext &, const Preprocessor &)> run) : run(std::move(run)) {}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &ci, llvm::StringRef) override {
    struct Consumer : ASTConsumer {
      std::function<void(ASTContext &, const Preprocessor &)> &run;
      const Preprocessor &pp;
      Consumer(std::function<void(ASTContext &, const Preprocessor &)> &run, const Preprocessor &pp) : run(run), pp(pp) {}
      void HandleTranslationUnit(ASTContext &ctx) override { run(ctx, pp); }
    };
    return std::make_unique<Consumer>(run, ci.getPreprocessor());
  }

private:
  std::function<void(ASTContext &, const Preprocessor &)> run;
};

// ------------------------------------------------------------------ the route

struct Options {
  std::string tracePath;  // reporting only: the correspondence's per-obligation traces
  std::string graphPath;  // `crust correspond` only: the graph to check (qualification)
  std::string bindingPath;  // `crust correspond` only: alignment bindings to check (qualification)
  std::vector<std::string> functions;  // verify: one; compose: producer, consumer
  std::string contracts, source;
  std::vector<std::string> includes, defines, systems, cflags;
  std::optional<std::string> target;
  std::map<int64_t, std::string> providers;  // L3c: dispatch provider id -> its own translation unit
};

std::optional<Refusal> parseOptions(int argc, char **argv, bool compose, Options &o) {
  std::optional<std::string> function, producer, consumer;
  for (int i = 2; i < argc; ++i) {
    const std::string a = argv[i];
    auto value = [&]() -> std::optional<std::string> {
      if (i + 1 >= argc) return std::nullopt;
      return std::string(argv[++i]);
    };
    std::optional<std::string> v;
    if (a == "--function" && !compose && !function) function = v = value();
    else if (a == "--producer" && compose && !producer) producer = v = value();
    else if (a == "--consumer" && compose && !consumer) consumer = v = value();
    else if (a == "--contracts" && o.contracts.empty()) { v = value(); if (v) o.contracts = *v; }
    else if (a == "-I") { v = value(); if (v) o.includes.push_back(*v); }
    else if (a == "-D") { v = value(); if (v) o.defines.push_back(*v); }
    else if (a == "--system") { v = value(); if (v) o.systems.push_back(*v); }
    else if (a == "--cflag") { v = value(); if (v) o.cflags.push_back(*v); }
    else if (a == "--target" && !o.target) { v = value(); o.target = v; }
    else if (a == "--correspondence-trace" && o.tracePath.empty()) { v = value(); if (v) o.tracePath = *v; }
    else if (a == "--graph" && o.graphPath.empty()) { v = value(); if (v) o.graphPath = *v; }
    else if (a == "--alignment-binding" && o.bindingPath.empty()) { v = value(); if (v) o.bindingPath = *v; }
    else if (a == "--provider" && !compose) {
      // L3c: --provider ID=PATH, the translation unit that defines dispatch provider ID.
      v = value();
      static const std::regex binding("(0|[1-9][0-9]{0,8})=(.+)");
      std::smatch m;
      if (v && (!std::regex_match(*v, m, binding) || o.providers.count(std::stoll(m[1].str()))))
        return Refusal{"malformed or repeated --provider binding: " + *v, "configuration"};
      if (v) o.providers[std::stoll(m[1].str())] = m[2].str();
    }
    else if (i == argc - 1 && !a.empty() && a[0] != '-') { o.source = a; continue; }
    else return Refusal{"unrecognized or repeated argument: " + a, "configuration"};
    if (!v) return Refusal{"missing value for " + a, "configuration"};
  }
  static const std::regex name("[A-Za-z_]\\w*");
  if (compose) {
    if (!producer || !consumer) return Refusal{"compose requires --producer and --consumer", "configuration"};
    o.functions = {*producer, *consumer};
  } else {
    if (!function) return Refusal{"verify requires --function", "configuration"};
    o.functions = {*function};
  }
  for (const auto &f : o.functions)
    if (!std::regex_match(f, name)) return Refusal{"invalid function name: " + f, "configuration"};
  if (o.contracts.empty()) return Refusal{"configured verification requires --contracts", "configuration"};
  if (o.source.empty()) return Refusal{"missing source file", "configuration"};
  return std::nullopt;
}

using Clock = std::chrono::steady_clock;
double since(Clock::time_point start) {
  return std::chrono::duration<double, std::milli>(Clock::now() - start).count();
}

// Fixed environment, as the qualified route's: the compiler reads no inherited
// variable (include paths, SDK, deployment target, configuration files).
void fixEnvironment() {
  std::vector<std::string> names;
  for (char **e = environ; *e; ++e) {
    const std::string entry = *e;
    names.push_back(entry.substr(0, entry.find('=')));
  }
  for (const auto &n : names) unsetenv(n.c_str());
  setenv("PATH", "/usr/bin:/bin", 1);
  setenv("LC_ALL", "C", 1);
}

// L3c: the facts the bounded cross-TU binding compares, from this unit's own AST: where the container and its
// interface base are declared (file and content digest), each interface slot's canonical type and calling
// convention, and the selected function's definition (canonical type, convention, linkage, file).
llvm::json::Object interfaceEvidence(ASTContext &ctx, const llvm::json::Object &row, const std::string &function,
                                     const std::map<std::string, std::string> &digests) {
  llvm::json::Object out;
  const auto &sm = ctx.getSourceManager();
  auto where = [&](SourceLocation loc) {
    const std::string name = sm.getFilename(sm.getFileLoc(loc)).str();
    const std::string real = realPath(name).value_or(name);
    std::string digest = digests.count(name) ? digests.at(name) : digests.count(real) ? digests.at(real) : "";
    return llvm::json::Object{{"file", real}, {"sha256", digest}, {"in_main_file", sm.isInMainFile(sm.getFileLoc(loc))}};
  };
  auto convention = [](QualType t) -> int64_t {
    const auto *f = t->getAs<FunctionType>();
    return f ? static_cast<int64_t>(f->getCallConv()) : -1;
  };
  const auto *param = row.getObject("parameter");
  const auto container = param ? param->getString("container") : std::nullopt;
  const auto first = param ? param->getString("first_member") : std::nullopt;
  const RecordDecl *record = nullptr;
  size_t containers = 0, definitions = 0;
  for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
    if (auto *fd = dyn_cast<FunctionDecl>(d); fd && fd->getName() == function && fd->doesThisDeclarationHaveABody()) {
      ++definitions;
      auto at = where(fd->getLocation());
      at["function"] = function;
      at["type"] = QualType(ctx.getCanonicalType(ctx.getPointerType(fd->getType()))).getAsString();
      at["calling_convention"] = convention(fd->getType());
      at["variadic"] = fd->isVariadic();
      at["linkage"] = fd->isExternallyVisible() ? "external" : "internal";
      out["definition"] = std::move(at);
    }
    if (!container) continue;
    if (auto *td = dyn_cast<TypedefDecl>(d); td && td->getName() == *container) {
      ++containers;
      record = td->getUnderlyingType()->getAsRecordDecl();
      auto at = where(td->getLocation());
      at["name"] = container->str();
      out["container"] = std::move(at);
    } else if (auto *rd = dyn_cast<RecordDecl>(d); rd && rd->getName() == *container && rd->isCompleteDefinition()) {
      ++containers;
      record = rd;
      auto at = where(rd->getLocation());
      at["name"] = "struct " + container->str();
      out["container"] = std::move(at);
    }
  }
  if (definitions != 1) out.erase("definition");
  // M1: each declared direct callee's canonical type and calling convention as this unit declares it.
  if (const auto *calls = param ? param->getArray("calls") : nullptr) {
    llvm::json::Object callees;
    for (const auto &item : *calls) {
      const auto name = item.getAsObject() ? item.getAsObject()->getString("function") : std::nullopt;
      if (!name) continue;
      for (auto *d : ctx.getTranslationUnitDecl()->decls())
        if (auto *fd = dyn_cast<FunctionDecl>(d); fd && fd->getName() == *name)
          callees[name->str()] = llvm::json::Object{
              {"type", QualType(ctx.getCanonicalType(ctx.getPointerType(fd->getType()))).getAsString()},
              {"calling_convention", convention(fd->getType())}, {"variadic", fd->isVariadic()}};
    }
    out["callees"] = std::move(callees);
  }
  if (containers != 1 || !record || !first) return out;
  for (const auto *f : record->fields()) {
    if (f->getName() != *first) continue;
    const auto *base = f->getType()->getAsRecordDecl();
    if (!base || !base->isCompleteDefinition()) break;
    auto at = where(base->getLocation());
    at["name"] = base->getName().str();
    llvm::json::Object slots;
    for (const auto *g : base->fields()) {
      const QualType t = g->getType();
      slots[g->getName().str()] = llvm::json::Object{  // owned: the AST does not outlive the receipt
       
          {"type", QualType(ctx.getCanonicalType(t)).getAsString()},
          {"calling_convention", t->isFunctionPointerType() ? convention(t->getPointeeType()) : -1}};
    }
    at["slots"] = std::move(slots);
    out["base"] = std::move(at);
  }
  return out;
}

struct Lowered {
  std::string ir, effect;
  std::string kernelIr;  // L3c: the caller graph with its bound providers embedded (empty: ir)
  llvm::json::Object interfaceEvidence;  // L3c: this unit's facts for the cross-TU binding
  llvm::json::Array trust;
  llvm::json::Value correspondence = nullptr;
  std::vector<std::string> premises;  // a consumed-record provider's rendered E1-E7 premises
  crust::Program program;
  crust::Result kernel;
};

const char *ensuresFor(const std::string &effect, unsigned line, bool shared = false, bool direct = false) {
  static const char *factory[] = {
      "every path returns NULL with nothing live, or the address of the constructed record's first member, "
      "carrying the ownership of the record and its owned child",
      "a successful exit satisfies every exit premise: the record is the whole allocation from the premised instance "
      "with its premised alignment; its descriptor member references the instance's storage; its owned child is "
      "installed, captured from the instance with a positive extent, and related to the extent member, which holds "
      "exactly that extent",
      "these exit premises are E1-E7 of the consumed-record provider entry contract except that alignment holds only "
      "through the declared allocator guarantee; no production call sequence or lifecycle is established"};
  static const char *provider[] = {
      "every entry resource (the consumed record and any child it owns) is released on every feasible exit, under "
      "the stated entry premises",
      "each release names the live base, the instance designated by the record's descriptor member and the captured "
      "extent (for the child, the premised extent member)",
      "no member of the record is read after the record is released",
      "the entry premises are not established here; callers must establish them"};
  static const char *instance[] = {"every acquired allocation is released on every feasible exit",
                                   "each release names the live base, the captured extent and the acquiring instance"};
  if (effect == "exported_record") return line < 3 ? factory[line] : nullptr;
  if (effect == "consumed_record") return line < 4 ? provider[line] : nullptr;
  static const char *borrowed[] = {
      "at every normal return the lent record is given back in its entry lifetime, with its entry evidence, its "
      "descriptor member designating the instance and its owned child installed and related (or, where the entry "
      "admits it, null): checked on the actual exit state",
      "nothing else is live and no loan is outstanding at return",
      "every cell of the record is unchanged (shared receiver)",
      "the entry premises are not established here; callers must establish them"};
  // DC1/DC2 (check.py): a direct record is given back with its entry identity; no allocation of it is claimed.
  static const char *directGiven =
      "at every normal return the lent record is given back with its entry identity (no allocation of the record is "
      "claimed: its storage provenance is not modeled), its descriptor member designating the child's instance and its "
      "owned child installed and related (or, where the entry admits it, null): checked on the actual exit state";
  if (effect == "borrowed_record" && direct && line == 0) return directGiven;
  if (effect == "borrowed_record") {
    if (!shared && line >= 2) ++line;  // the unchanged-cells line belongs to a shared receiver only
    return line < 4 ? borrowed[line] : nullptr;
  }
  return line < 2 ? instance[line] : nullptr;
}

}  // namespace

int crust::frontend::runNativeRoute(int argc, char **argv) {
  const bool resourceLoop = std::string(argv[1]) == "verify-l1" || std::string(argv[1]) == "check-l1";
  if (std::string(argv[1]) == "check-components") {
    const auto input = argc == 3 ? readFile(argv[2],4096) : std::nullopt;
    return input && (checkLoanGraph(*input) || checkGrowthGraph(*input)) ? 0 : 2;
  }
  if (std::string(argv[1]) == "check-l0" || std::string(argv[1]) == "check-l1") {
    // Standalone cut qualification. No source or function verdict.
    const auto input = argc == 3 ? readFile(argv[2],4096) : std::nullopt;
    const bool ok = input && (resourceLoop ? l1::check : l0::check)(*input);
    llvm::outs() << (ok ? "accepted" : "refused") << "\n";
    return ok ? 0 : 2;
  }
  const auto started = Clock::now();
  // `crust closure` (L1): a factory's or borrowed provider's returns against a provider's entry premises,
  // with the same two-function configuration, correspondence and source binding as `compose`.
  const bool closing = std::string(argv[1]) == "closure";
  const bool composing = std::string(argv[1]) == "compose" || closing;
  // `crust correspond`: the independent correspondence alone, on a supplied graph.
  // A qualification instrument: it issues no verification status.
  const bool correspondOnly = std::string(argv[1]) == "correspond";
  llvm::json::Object receipt{{"engine", "crust native configured route (N2, N3): in-process Clang, shared audit and "
                                        "configured lowering, linked native kernel"},
                             // What actually ran: each entry is updated when its phase completes.
                             {"assurance", llvm::json::Object{
                                 {"source_correspondence", "not performed"},
                                 {"kernel", "not performed"},
                                 {"composition", composing ? "not performed" : "not applicable"},
                                 {"lean_replay", "not performed"}}},
                             {"evidence_class", "none: no verification result"}};
  llvm::json::Object timings;
  // The phase ledger: a phase is recorded only when it has completed successfully.
  // native_verified requires every required phase; the ledger is in every receipt.
  llvm::json::Object phases;
#ifdef CRUST_FAULT_INJECTION
  // Qualification build only (crust-fault): omit recording one named phase, so the
  // controls can show that native_verified is then not issued.
  const char *omitEnv = std::getenv("CRUST_FAULT_OMIT_PHASE");
  const std::string omitPhase = omitEnv ? omitEnv : "";
  const bool skewBinding = std::getenv("CRUST_FAULT_BINDING_SKEW") != nullptr;  // read before the environment is fixed
#endif
  auto completed = [&](const char *name) {
#ifdef CRUST_FAULT_INJECTION
    if (omitPhase == name) return;
#endif
    phases[name] = "completed";
  };
  auto finish = [&](const char *status, int code, const Refusal *refusal = nullptr) {
    receipt["status"] = status;
    receipt["phases"] = llvm::json::Object(phases);
    if (refusal) {
      receipt["reason"] = refusal->message;
      if (!refusal->failure.empty()) receipt["failure"] = refusal->failure;
    }
    timings["end_to_end"] = since(started);
    receipt["timings_ms"] = std::move(timings);
    llvm::outs() << llvm::formatv("{0:2}\n", llvm::json::Value(std::move(receipt)));
    return code;
  };
  auto unsupported = [&](const Refusal &r) { return finish("unsupported", 2, &r); };

  fixEnvironment();
  receipt["environment"] = "fixed: PATH=/usr/bin:/bin LC_ALL=C; no inherited compiler variables";
  // Configuration and contracts.
  auto phase = Clock::now();
  Options o;
  if (auto r = parseOptions(argc, argv, composing, o)) return unsupported(*r);
  const auto source = realPath(o.source);
  if (!source) return unsupported({"cannot resolve source file", "configuration"});
  receipt["source"] = *source;
  receipt[composing ? "functions" : "function"] =
      composing ? llvm::json::Value(llvm::json::Array{o.functions[0], o.functions[1]}) : llvm::json::Value(o.functions[0]);
  const auto supplied = readFile(o.contracts, 65536);
  if (!supplied) return unsupported({"contract file unreadable or exceeds size budget", "configuration"});
  components::Contract spec;
  const bool loop = resourceLoop || std::string(argv[1]) == "verify-l0";
  if (!loop && !integralNumbersOnly(*supplied)) return unsupported({"contract numbers must be integers", ""});
  auto parsed = llvm::json::parse(loop ? "[]" : *supplied);
  if (!parsed) {
    const auto message = llvm::toString(parsed.takeError());
    return unsupported({"malformed contract: " + message, ""});
  }
  const auto *rows = parsed->getAsArray();
  if (!rows) return unsupported({"expected standalone declarations", ""});
  llvm::json::Array normalized;
  for (const auto &row : *rows) {
    llvm::json::Value out = nullptr;
    if (auto r = normalize(row, out, spec)) return unsupported(*r);
    normalized.push_back(std::move(out));
  }
  const bool component = !spec.mode.empty();
  if ((loop || component) && (!o.providers.empty() || !o.tracePath.empty() || !o.bindingPath.empty() ||
               o.target || !o.defines.empty() || !o.cflags.empty()))
    return unsupported({component ? "unsupported component configuration" : resourceLoop ? "unsupported L1 configuration" : "unsupported L0 configuration", "configuration"});
  std::string normalizedText = llvm::formatv("{0}", llvm::json::Value(llvm::json::Array(normalized))).str();
  // Every key and value in the loan grammar is a checked identifier, fixed
  // token or integer. Extra key separators indicate a duplicate input key.
  if (component && (std::string(argv[1]) != "verify" || rows->size()!=1 ||
                    spec.function!=o.functions.front() ||
                    std::count(supplied->begin(),supplied->end(),':')!=
                    std::count(normalizedText.begin(),normalizedText.end(),':')))
    return unsupported({"invalid component binding or duplicate fields",""});
  // L3c: unit scoping. A function pinned as a dispatch provider is defined in its own unit: its row binds
  // only in that unit's run, and the rows that pin providers bind only outside it.
  std::set<std::string> pinnedProviders;
  auto pinsOf = [](const llvm::json::Object *r) -> const llvm::json::Array * {
    const auto *param = r ? r->getObject("parameter") : nullptr;
    const auto *iface = param ? param->getObject("interface") : nullptr;
    return iface ? iface->getArray("providers") : nullptr;
  };
  // M1: a direct-call pin (`calls`) scopes rows as an interface provider pin does.
  auto callsOf = [](const llvm::json::Object *r) -> const llvm::json::Array * {
    const auto *param = r ? r->getObject("parameter") : nullptr;
    return param ? param->getArray("calls") : nullptr;
  };
  for (const auto &row : normalized)
    for (const auto *pins : {pinsOf(row.getAsObject()), callsOf(row.getAsObject())})
      if (pins)
        for (const auto &p : *pins)
          if (const auto *q = p.getAsObject(); q && q->getString("function")) pinnedProviders.insert(q->getString("function")->str());
  auto inUnitOf = [&](const llvm::json::Object *r, const std::string &selected) {
    const auto f = r ? r->getString("function") : std::nullopt;
    if (!f) return true;
    if (pinnedProviders.count(f->str()) && *f != selected) return false;
    if ((pinsOf(r) || callsOf(r)) && pinnedProviders.count(selected) && *f != selected) return false;
    return true;
  };

  receipt["contracts_sha256"] = sha(*supplied);
  receipt["normalized_contracts"] = llvm::json::Array(normalized);
  // Scope: the three configured routes of N2.
  std::vector<std::string> effects;
  for (const auto &f : o.functions) {
    std::string effect;
    for (const auto &row : normalized) {
      const auto *r = row.getAsObject();
      if (!r || r->getString("function") != llvm::StringRef(f)) continue;
      const auto e = r->getString("effect");
      const auto *list = r->getArray("parameter");
      if (e && (*e == "consumed_record" || *e == "borrowed_record" || *e == "exported_record" ||
                (*e == "scalar_function" && list && !list->empty())))
        effect = e->str();
    }
    if (loop || component) effect = component ? "components" : resourceLoop ? "l1" : "l0";
    if (effect.empty())
      return unsupported({"no allocator-instance, factory or consumed-record provider contract for " + f +
                              " (outside the native configured route)", "configuration"});
    effects.push_back(effect);
  }
  if (closing && ((effects[0] != "exported_record" && effects[0] != "borrowed_record") ||
                  (effects[1] != "borrowed_record" && effects[1] != "consumed_record")))
    return unsupported({"closure requires an exported-record or borrowed-record producer and a borrowed-record or "
                        "consumed-record consumer", "configuration"});
  if (composing && !closing && (effects[0] != "exported_record" || effects[1] != "consumed_record"))
    return unsupported({"composition requires an exported-record producer and a consumed-record consumer", "configuration"});
  timings["configuration_and_contracts"] = since(phase);
  completed("configuration");

  // Compiler identity and effective configuration.
  phase = Clock::now();
  llvm::json::Object identity;
  if (auto r = compilerIdentity(identity)) {
    receipt["compiler"] = std::move(identity);
    return unsupported(*r);
  }
  const auto resource = *realPath(CRUST_CLANG_RESOURCE_DIR);
  std::vector<std::string> profile{"--no-default-config", "-std=c11", "-nostdinc", "-fno-modules", "-pedantic-errors", "-Werror"};
  const auto native = effectiveTriple({"--no-default-config"});
  if (!native) return unsupported({"the effective target triple cannot be established", "infrastructure"});
  std::vector<std::string> configured;
  if (auto r = configurationFlags(o.defines, o.target, o.cflags, *native, configured)) return unsupported(*r);
  configured.push_back("-Wno-gnu-zero-variadic-macro-arguments");
  profile.insert(profile.end(), configured.begin(), configured.end());
  std::vector<std::string> includes, absent, systems{resource + "/include"}, roots;
  for (const auto &i : o.includes) {
    if (auto real = realPath(i)) includes.push_back(*real), roots.push_back(*real);
    else if (!llvm::sys::fs::exists(i)) {
      llvm::SmallString<256> missing(i);
      llvm::sys::fs::make_absolute(missing);
      llvm::sys::path::remove_dots(missing, true);
      includes.push_back(std::string(missing));
      absent.push_back(std::string(missing));
    } else return unsupported({"include directory cannot be resolved: " + i, "configuration"});
  }
  for (const auto &s : o.systems) {
    auto real = realPath(s);
    if (!real || !llvm::sys::fs::is_directory(*real)) return unsupported({"expected header directory " + s, "configuration"});
    systems.push_back(*real);
  }
  for (const auto &s : systems) roots.push_back(s);
  std::vector<std::string> args{"clang"};
  args.insert(args.end(), profile.begin(), profile.end());
  for (const char *a : {"-x", "c"}) args.push_back(a);
  for (const auto &i : includes) args.push_back("-I"), args.push_back(i);
  for (const auto &s : systems) args.push_back("-isystem"), args.push_back(s);
  args.push_back("-resource-dir");
  args.push_back(resource);
  llvm::json::Array flagList, includeList, absentList, systemList;
  for (const auto &f : profile) flagList.push_back(f);
  for (const auto &i : includes) includeList.push_back(i);
  for (const auto &i : absent) absentList.push_back(i);
  for (const auto &s : systems) systemList.push_back(s);
  identity["effective_target"] = *native;
  receipt["compiler"] = std::move(identity);
  receipt["profile"] = llvm::json::Object{{"flags", std::move(flagList)}, {"include_dirs", std::move(includeList)},
                                          {"absent_include_dirs", std::move(absentList)},
                                          {"system_dirs", std::move(systemList)}, {"target", *native},
                                          {"environment", "fixed native C11"}};
  timings["compiler_identity"] = since(phase);
  completed("compiler_identity");

  auto fs = llvm::makeIntrusiveRefCnt<SnapshotFileSystem>(*source, roots);
  // Private scratch for the preprocessor output and the audit receipt.
  llvm::SmallString<128> scratch;
  if (llvm::sys::fs::createUniqueDirectory("crust-native", scratch))
    return unsupported({"cannot create a private scratch directory", "infrastructure"});
  llvm::scope_exit cleanup([&] { llvm::sys::fs::remove_directories(scratch); });

  if (correspondOnly) {
    auto fsOnly = llvm::makeIntrusiveRefCnt<SnapshotFileSystem>(*source, roots);
    auto graph = readFile(o.graphPath, 64u * 1024u * 1024u);
    if (o.graphPath.empty() || !graph) return unsupported({"correspond requires a readable --graph", "configuration"});
    llvm::json::Object trace;
    std::optional<crust::correspondence::Outcome> outcome;
    std::optional<llvm::json::Value> correspondBinding;
    if (!o.bindingPath.empty()) {
      auto text = readFile(o.bindingPath, 1u << 20);
      auto value = text ? llvm::json::parse(*text) : llvm::Expected<llvm::json::Value>(llvm::createStringError("missing"));
      if (!value || !value->getAsArray()) {
        if (!value) llvm::consumeError(value.takeError());
        return unsupported({"correspond requires a readable --alignment-binding array", "configuration"});
      }
      correspondBinding = std::move(*value);
    }
    auto syntax = args;
    syntax.push_back("-fsyntax-only");
    syntax.push_back(*source);
    std::string sourceText;
    auto parsed = compile(syntax, std::make_unique<CorrespondenceAction>([&](ASTContext &ctx, const Preprocessor &pp) {
      sourceText = fsOnly->bytes(*source).value_or("");
      crust::correspondence::Session session(ctx, sourceText, &pp);
      llvm::json::Array scoped;
      for (const auto &row : normalized)
        if (inUnitOf(row.getAsObject(), o.functions[0])) scoped.push_back(row);
      outcome = session.check(o.functions[0], *graph, scoped, sha(sourceText), &trace,
                              correspondBinding ? correspondBinding->getAsArray() : nullptr);
    }), fsOnly);
    if (!parsed.ok || !outcome) return unsupported({"Clang rejected the correspondence parse: " + parsed.diagnostics.substr(0, 1024), ""});
    llvm::json::Object out{{"correspondence", "qualification instrument: no verification status"},
                           {"trace", std::move(trace)}};
    llvm::outs() << llvm::formatv("{0}\n", llvm::json::Value(std::move(out)));
    return outcome->refusal ? 2 : 0;
  }

  // Production-token digest: preprocessing with and without CRUST_ANALYSIS.
  phase = Clock::now();
  std::string digests[2];
  for (int k = 0; k < 2; ++k) {
    const std::string output = (scratch + "/preprocessed-" + std::to_string(k)).str();
    auto pre = args;
    if (k) pre.push_back("-DCRUST_ANALYSIS=1");
    for (const auto &a : {std::string("-E"), std::string("-P"), std::string("-o"), output, *source}) pre.push_back(a);
    const auto run = compile(pre, std::make_unique<PrintPreprocessedAction>(), fs);
    if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
    if (!run.ok) return unsupported({"frozen preprocessing failed: " + run.diagnostics.substr(0, 2048), ""});
    auto bytes = readFile(output, 96u * 1024u * 1024u);
    if (!bytes) return unsupported({"could not compare frozen production and analysis preprocessing", "infrastructure"});
    digests[k] = sha(*bytes);
  }
  if (digests[0] != digests[1])
    return unsupported({"analysis preprocessing changes tokens; use the restricted inline route", ""});
  receipt["production_analysis_tokens_sha256"] = digests[0];
  timings["token_digest"] = since(phase);
  completed("source_snapshot");  // the frozen snapshot and its production-token digest

  if (loop || component) {
    l1::Spec binding;
    if (resourceLoop && !l1::parse(*supplied,binding)) return unsupported({"unsupported L1 binding",""});
    receipt.erase("normalized_contracts");
    receipt["engine"] = component ? "CRust component checked loan" : resourceLoop ? "CRust L1 checked append" : "CRust L0 checked unsigned doubling";
    auto syntax = args;
    syntax.push_back("-fsyntax-only");
    syntax.push_back(*source);
    if (component) {
      const auto path = (scratch + "/component-audit.json").str();
      std::string triple;
      std::set<std::string> opts{spec.function,"--scoped-admission"};
      if (spec.grows()) opts.insert(spec.query);
      auto audit = compile(syntax,std::make_unique<AuditAction>(path,opts,&triple),fs);
      if (!audit.ok || !fs->refusal.empty())
        return unsupported({"component declaration audit: " + audit.diagnostics.substr(0,512),""});
      auto data = readFile(path,256u*1024u*1024u);
      if (!data) return unsupported({"missing component audit","internal"});
      auto result = llvm::json::parse(*data);
      if (!result) { llvm::consumeError(result.takeError()); return unsupported({"invalid audit","internal"}); }
      auto *events = result->getAsObject() ? result->getAsObject()->getObject("events") : nullptr;
      if (!events || !events->get(spec.function) || (spec.grows() && !events->get(spec.query))) return unsupported({"unbound loan",""});
      completed("admission");
      if (!phases.get("admission")) return unsupported({"missing admission","internal"});
      if (auto *compiler = receipt.getObject("compiler")) (*compiler)["compiled_target"] = triple;
    }
    std::string graph;
    auto first = compile(syntax,std::make_unique<CorrespondenceAction>([&](ASTContext &ctx, const Preprocessor &) {
      graph = component ? components::lower(ctx,spec) : (resourceLoop ? l1::lower : l0::lower)(ctx,o.functions.front(),*supplied);
    }),fs);
    if (!first.ok || (graph.empty() && o.graphPath.empty()) || !fs->refusal.empty())
      return unsupported({(component ? "outside component source fragment: " : resourceLoop ? "outside L1 source fragment: " : "outside L0 source fragment: ") + first.diagnostics.substr(0,512), ""});
    // With a supplied graph, exercise independent correspondence even
    // when the lowerer refuses. Both checks are required for acceptance.
    if (!graph.empty()) completed("lowering");
    const auto candidate = o.graphPath.empty() ? std::optional<std::string>(graph) : readFile(o.graphPath,4096);
    if (!candidate) return unsupported({(component ? "cannot read component graph" : resourceLoop ? "cannot read L1 graph" : "cannot read L0 graph"),"configuration"});
    bool matched = false;
    auto second = compile(syntax,std::make_unique<CorrespondenceAction>([&](ASTContext &ctx, const Preprocessor &) {
      matched = component ? components::corresponds(ctx,spec,*candidate) : resourceLoop ? l1::corresponds(ctx,o.functions.front(),*candidate,binding)
                             : l0::corresponds(ctx,o.functions.front(),*candidate);
    }),fs);
    if (!second.ok || !fs->refusal.empty())
      return unsupported({(component ? "component second parse refused" : resourceLoop ? "L1 second parse refused" : "L0 second parse refused"),""});
    if (!matched) return unsupported({(component ? "independent component correspondence refused" : resourceLoop ? "independent L1 correspondence refused" : "independent L0 correspondence refused"),""});
    if (graph.empty() || graph != *candidate)
      return unsupported({(component ? "component source, contract or loan mismatch" : resourceLoop ? "L1 source, contract or cut mismatch" : "L0 source, contract or cut mismatch"),""});
    completed("correspondence");
    if (!(component ? (spec.grows() ? checkGrowthGraph(graph) : checkLoanGraph(graph)) : (resourceLoop ? l1::check : l0::check)(graph))) return unsupported({(component ? "component loan obligations failed" : resourceLoop ? "L1 cut obligations failed" : "L0 cut obligations failed"),""});
    completed(component ? "loan" : "cut");
    for (const char *key : {"configuration","compiler_identity","source_snapshot","lowering","correspondence",component ? "loan" : "cut"})
      if (!phases.get(key)) return unsupported({(component ? "missing component phase" : resourceLoop ? "missing L1 phase" : "missing L0 phase"),"internal"});
    if (!fs->digests.count(*source)) return unsupported({(component ? "missing component source identity" : resourceLoop ? "missing L1 source identity" : "missing L0 source identity"),"internal"});
    llvm::json::Object deps;
    for (const auto &[file,digest] : fs->digests) deps[file] = digest;
    receipt["dependencies"] = std::move(deps);
    receipt["source_sha256"] = fs->digests.at(*source);
    receipt["graph"] = graph;
    receipt["graph_sha256"] = sha(graph);
    if (component) {
      receipt["assurance"] = llvm::json::Object{{"source_correspondence","independent configured parse"},
          {"kernel","closed loan graph and checked selection"},{"lean_replay","separate reference route"}};
      if (spec.grows()) {
        for (const auto& [suffix,expected] : spec.headers) {
          unsigned n=0;
          for (const auto& [path,h] : fs->digests)
            if (llvm::StringRef(path).ends_with("/"+suffix)) {
              if (h!=expected) return unsupported({"growth allocator identity",""});
              ++n;
            }
          if (n!=1) return unsupported({"growth allocator header",""});
        }
        auto begin=graph.find("loan1 ");
        auto provider=graph.substr(begin,graph.find("checked remaining",begin)-begin);
        receipt["projected_provider"]=llvm::json::Object{{"function",spec.query},{"graph",provider},
          {"graph_sha256",sha(provider)},{"evidence","same frozen translation, rechecked definition and component contract"}};
        (*receipt.getObject("assurance"))["kernel"]="checked acquisition, replacement and conditional growth";
      }
      receipt["contract"] = normalized.front();
      receipt["evidence_class"] = spec.grows() ?
          "conditional finite normal returns, caller and external allocator obligations undischarged" :
          "conditional finite normal returns";
      return finish("components_native_verified",0);
    }
    if (resourceLoop) {
      if (fs->digests.at(*source) != binding.unit)
        return unsupported({"unregistered L1 source",""});
      for (const auto &[suffix,expected] : binding.headers) {
        unsigned matches = 0;
        for (const auto &[path,digest] : fs->digests)
          if (path.size() >= suffix.size() && path.compare(path.size()-suffix.size(),suffix.size(),suffix)==0) {
            if (digest != expected) return unsupported({"L1 header mismatch",""});
            ++matches;
          }
        if (matches != 1) return unsupported({"L1 header binding",""});
      }
      receipt["assurance"] = llvm::json::Object{{"source_correspondence","separate configured parse"},
          {"kernel","L1 closed packet and checked arithmetic"},{"lean_replay","separate reference route"}};
      receipt["evidence_class"] = "conditional finite normal returns, corrected property only";
      receipt["requires"] = graph.substr(graph.find("requires"), graph.find("ensures") - graph.find("requires"));
      receipt["ensures"] = graph.substr(graph.find("ensures"), graph.find("layout") - graph.find("ensures"));
      return finish("l1_native_verified",0);
    }
    receipt["assurance"] = llvm::json::Object{{"source_correspondence","separate configured parse"},
        {"kernel","L0 cut and bounded arithmetic"},{"lean_replay","separate reference route"}};
    receipt["evidence_class"] = "finite normal return partial correctness, no termination claim";
    receipt["requires"] = "need <= SIZE_MAX / 2";
    receipt["ensures"] = "result >= need and every doubling is free of wrap";
    return finish("l0_native_verified",0);
  }

  // Alignment derived from a public configuration constant: bound from this unit's
  // configured snapshot before lowering, which then receives the bound value.
  llvm::json::Array bindings;
  std::vector<std::string> bindingPremises;
  bool anyDerived = false;
  for (const auto &row : normalized) {
    const auto *r = row.getAsObject();
    const auto *param = r ? r->getObject("parameter") : nullptr;
    if (r && r->getString("effect") == llvm::StringRef("allocator_acquire") && param && param->get("alignment") &&
        param->get("alignment")->getAsObject())
      anyDerived = true;
  }
  if (anyDerived) {
    MacroTable macros;
    {
      auto pre = args;
      pre.push_back("-E");
      pre.push_back(*source);
      const auto run = compile(pre, std::make_unique<MacroTableAction>(macros), fs);
      if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
      if (!run.ok) return unsupported({"frozen translation macro table unavailable", ""});
    }
    const auto *profile = receipt.getObject("profile");
    llvm::json::Object profileKeys;
    for (const char *k : {"flags", "include_dirs", "absent_include_dirs", "system_dirs", "target"})
      if (profile && profile->get(k)) profileKeys[k] = *profile->get(k);
    const std::string configurationDigest = sha(llvm::formatv("{0}", llvm::json::Value(std::move(profileKeys))).str());
    // The location-independent semantic configuration identity (version 2) and its provenance.
    std::string preprocessed;
    std::set<std::string> entered;
    {
      auto pre = args;
      for (const auto &a : {std::string("-E"), std::string("-P"), *source}) pre.push_back(a);
      const auto run = compile(pre, std::make_unique<PreprocessedIdentityAction>(preprocessed, entered), fs);
      if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
      if (!run.ok) return unsupported({"frozen translation preprocessed unit unavailable", ""});
    }
    auto strings = [&](const char *k) {
      std::vector<std::string> out;
      if (profile && profile->getArray(k))
        for (const auto &v : *profile->getArray(k))
          if (auto x = v.getAsString()) out.push_back(x->str());
      return out;
    };
    const auto includeDirs = strings("include_dirs"), absentDirs = strings("absent_include_dirs"),
               systemDirs = strings("system_dirs"), flags = strings("flags");
    std::vector<std::string> rootPaths;
    std::vector<bool> rootPresent;
    llvm::json::Array roots;
    for (const auto &d : includeDirs) {
      const bool absentRoot = std::find(absentDirs.begin(), absentDirs.end(), d) != absentDirs.end();
      roots.push_back(llvm::json::Object{{"role", "user"}, {"state", absentRoot ? "absent" : "present"}});
      rootPaths.push_back(d);
      rootPresent.push_back(!absentRoot);
    }
    for (const auto &d : systemDirs) {
      roots.push_back(llvm::json::Object{{"role", "system"}, {"state", "present"}});
      rootPaths.push_back(d);
      rootPresent.push_back(true);
    }
    const std::string sourceReal = realPath(*source).value_or(*source);
    const std::string sourceDir = llvm::sys::path::parent_path(sourceReal).str();
    std::vector<std::tuple<int64_t, std::string, std::optional<std::string>>> entries;
    for (const auto &dependency : entered) {
      const std::string real = realPath(dependency).value_or(dependency);
      std::optional<size_t> root;
      for (size_t i = 0; i < rootPaths.size() && !root; ++i) {
        if (!rootPresent[i]) continue;
        std::string base = realPath(rootPaths[i]).value_or(rootPaths[i]);
        while (base.size() > 1 && base.back() == '/') base.pop_back();
        if (llvm::StringRef(real).starts_with(base + "/")) root = i;
      }
      const std::string base = root ? realPath(rootPaths[*root]).value_or(rootPaths[*root]) : sourceDir;
      std::optional<std::string> digest;
      if (fs->digests.count(dependency)) digest = fs->digests.at(dependency);
      else if (fs->digests.count(real)) digest = fs->digests.at(real);
      entries.emplace_back(root ? static_cast<int64_t>(*root) : -1, relativePath(real, base), digest);
    }
    std::sort(entries.begin(), entries.end(),
              [](const auto &a, const auto &b) { return std::tie(std::get<0>(a), std::get<1>(a)) <
                                                        std::tie(std::get<0>(b), std::get<1>(b)); });
    llvm::json::Array dependencyRows;
    for (const auto &[root, path, digest] : entries)
      dependencyRows.push_back(llvm::json::Object{
          {"root", root < 0 ? llvm::json::Value(nullptr) : llvm::json::Value(root)}, {"path", path},
          {"sha256", digest ? llvm::json::Value(*digest) : llvm::json::Value(nullptr)}});
    llvm::json::Array flagRows;
    for (const auto &f : flags) flagRows.push_back(f);
    llvm::json::Object components{
        {"version", 2}, {"compiler", llvm::json::Object{{"llvm", "22.1.8"}, {"target", *native}}},
        {"flags", std::move(flagRows)}, {"roots", std::move(roots)}, {"dependencies", std::move(dependencyRows)},
        {"preprocessed_sha256", sha(preprocessed)}};
    const std::string componentsText = llvm::formatv("{0}", llvm::json::Value(llvm::json::Object(components))).str();
    llvm::json::Object configurationIdentity{{"version", 2}, {"sha256", sha(componentsText)},
                                             {"components", std::move(components)}};
    auto toArray = [](const std::vector<std::string> &v) {
      llvm::json::Array out;
      for (const auto &x : v) out.push_back(x);
      return out;
    };
    llvm::json::Object configurationProvenance{{"source", sourceReal}, {"include_dirs", toArray(includeDirs)},
                                               {"absent_include_dirs", toArray(absentDirs)},
                                               {"system_dirs", toArray(systemDirs)}};
    for (auto &row : normalized) {
      auto *r = row.getAsObject();
      auto *param = r ? r->getObject("parameter") : nullptr;
      if (!r || r->getString("effect") != llvm::StringRef("allocator_acquire") || !param || !param->get("alignment") ||
          !param->get("alignment")->getAsObject())
        continue;
      const auto *spec = derivedSpec(*param->get("alignment"));
      if (!spec) return unsupported({"malformed derived alignment contract", ""});
      auto str = [&](const char *k) { return spec->getString(k)->str(); };
      if (*native != str("target")) return unsupported({"derived alignment configured for another target", ""});
      const std::string suffix = "/" + str("configuration_header");
      std::vector<std::string> matches;
      for (const auto &[path, digest] : fs->digests)
        if (llvm::StringRef(path).ends_with(suffix)) matches.push_back(path);
      if (matches.empty())
        return unsupported({"derived alignment configuration header is not a dependency of the analysed unit", ""});
      if (matches.size() > 1)
        return unsupported({"derived alignment configuration header is ambiguous in the analysed unit", ""});
      if (fs->digests.at(matches[0]) != str("configuration_sha256"))
        return unsupported({"derived alignment configuration header differs from its recorded identity", ""});
      const auto constant = str("constant");
      if (!macros.count(constant))
        return unsupported({"derived alignment constant is not defined by the analysed unit", ""});
      const auto preprocessor = evaluateMacro(macros, constant);
      if (!preprocessor)
        return unsupported({"derived alignment constant is not an object-like integer constant", ""});
      std::optional<int64_t> compiled;
      {
        const std::string probe = (scratch + "/crust-alignment-probe.c").str();
        const std::string text =
            "#include <" + str("include") + ">\nstruct crust_alignment_probe { char bytes[(" + constant + ")]; };\n";
        {
          std::ofstream out(probe, std::ios::binary);  // in the private scratch directory
          out << text;
        }
        fs->addProbe(probe, text);
        auto syntax = args;
        for (const auto &a : {std::string("-fsyntax-only"), std::string("-Werror=vla"), probe}) syntax.push_back(a);
        const auto run = compile(syntax, std::make_unique<ConstantProbeAction>(compiled), fs);
        if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
        if (!run.ok) compiled.reset();
      }
#ifdef CRUST_FAULT_INJECTION
      // Qualification build only: skew one mechanism so the disagreement control is reachable.
      if (compiled && skewBinding) *compiled += 1;
#endif
      if (!compiled)
        return unsupported({"derived alignment constant is not an integer constant expression of the configured compiler",
                            ""});
      if (*compiled != *preprocessor) return unsupported({"derived alignment extraction mechanisms disagree", ""});
      const int64_t value = *preprocessor;
      if (!(value > 0 && value <= 4096 && (value & (value - 1)) == 0))
        return unsupported({"derived alignment is not a power of two up to 4096", ""});
      const auto *prov = spec->getObject("provenance");
      const auto function = r->getString("function").value_or("").str();
      llvm::json::Object binding{
          {"function", function}, {"constant", constant}, {"value", value}, {"include", str("include")},
          {"configuration_header", llvm::json::Object{{"path", matches[0]}, {"sha256", fs->digests.at(matches[0])}}},
          {"target", *native}, {"configuration_sha256", configurationDigest},
          {"mechanisms", llvm::json::Object{{"preprocessor", *preprocessor}, {"constant_expression", *compiled}}},
          {"provenance", llvm::json::Object(*prov)},
          {"configuration_identity", llvm::json::Object(configurationIdentity)},
          {"configuration_provenance", llvm::json::Object(configurationProvenance)}};
      bindingPremises.push_back(
          function + " alignment " + std::to_string(value) + " bytes is " + constant + ", bound from " + matches[0] +
          " (sha256 " + fs->digests.at(matches[0]) + ") of " + prov->getString("library")->str() + " at " +
          prov->getString("revision")->str() + " (" + prov->getString("qualification")->str() +
          "), evaluated in the configured profile by preprocessing and by constant expression; the published "
          "guarantee is a trusted behavioural premise: that " + function +
          " and any custom allocator honour it is not established");
      bindings.push_back(std::move(binding));
      (*param)["alignment"] = value;  // lowering receives the bound value
    }
    normalizedText = llvm::formatv("{0}", llvm::json::Value(llvm::json::Array(normalized))).str();
    receipt["alignment_binding"] = llvm::json::Array(bindings);
    completed("alignment_binding");
  }

  // Admission and configured lowering: the audit plugin's consumer, per function.
  // `verify` binds the normalized file as the qualified route does. `compose` binds
  // each function against the rows other than the other function's own definition
  // rows: exactly the file the qualified route is given for that function alone.
  // L3 review: the effective contract of this run, its unit-scoped normalized rows, canonically serialized
  // (compact, keys sorted) and digested; a dispatch provider's pin names it.
  if (!composing && !o.functions.empty()) {
    llvm::json::Array scoped;
    for (const auto &row : normalized)
      if (inUnitOf(row.getAsObject(), o.functions[0])) scoped.push_back(row);
    receipt["effective_contracts_sha256"] = sha(llvm::formatv("{0}", llvm::json::Value(std::move(scoped))).str());
  }
  auto contractFor = [&](size_t n) -> std::optional<std::string> {
    std::string text = normalizedText;
    {
      llvm::json::Array rowsFor;
      for (const auto &row : normalized) {
        const auto *r = row.getAsObject();
        const auto f = r ? r->getString("function") : std::nullopt;
        if (composing && r && f && *f == o.functions[1 - n] && o.functions[1 - n] != o.functions[n]) continue;
        if (!inUnitOf(r, o.functions[n])) continue;
        rowsFor.push_back(row);
      }
      text = llvm::formatv("{0}", llvm::json::Value(std::move(rowsFor))).str();
    }
    const std::string path = (scratch + "/function-contracts-" + std::to_string(n) + ".json").str();
    std::ofstream out(path, std::ios::binary);
    out << text;
    if (!out) return std::nullopt;
    return path;
  };
  std::vector<Lowered> lowered;
  std::string compiledTriple;
  double lowering = 0, kernel = 0;
  for (size_t n = 0; n < o.functions.size(); ++n) {
    const auto &name = o.functions[n];
    phase = Clock::now();
    const std::string auditReceipt = (scratch + "/audit-" + std::to_string(n) + ".json").str();
    const auto contractPath = contractFor(n);
    if (!contractPath) return unsupported({"cannot write the normalized contracts", "infrastructure"});
    std::set<std::string> options{name, "--lower=" + *contractPath, "--scoped-admission", "--literal-array-bounds",
                                  "--layout-operands", "--resource-operands"};
    auto run = [&](const std::set<std::string> &opts) {
      auto syntax = args;
      syntax.push_back("-fsyntax-only");
      syntax.push_back(*source);
      std::string triple;
      auto result = compile(syntax, std::make_unique<AuditAction>(auditReceipt, opts, &triple), fs);
      result.triple = triple;
      return result;
    };
    auto result = run(options);
    if (!result.ok && result.diagnostics.find("enumerator value which exceeds the range of 'int'") != std::string::npos) {
      // The qualified route's single retry of the unchanged frozen unit.
      auto retry = options;
      retry.insert("--unused-enum-retry");
      result = run(retry);
    }
    if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
    if (!result.ok) return unsupported({"Clang rejected production TU: " + result.diagnostics.substr(0, 2048), ""});
    if (compiledTriple.empty()) compiledTriple = result.triple;
    else if (compiledTriple != result.triple) return unsupported({"compiled targets differ between functions", "infrastructure"});
    auto text = readFile(auditReceipt, 256u * 1024u * 1024u);
    auto record = text ? llvm::json::parse(*text) : llvm::Expected<llvm::json::Value>(llvm::createStringError("missing"));
    if (!record) {
      llvm::consumeError(record.takeError());
      return unsupported({"the audit produced no receipt", "internal"});
    }
    const auto *events = record->getAsObject() ? record->getAsObject()->getObject("events") : nullptr;
    const auto *lowerings = record->getAsObject() ? record->getAsObject()->getObject("lowered") : nullptr;
    const auto *module = lowerings ? lowerings->getObject(name) : nullptr;
    if (!events || !events->get(name)) return unsupported({"missing selected definition", ""});
    if (!module || !module->getString("ir")) return unsupported({"no configured lowering for " + name, ""});
    if (module->get("unresolved_entries")) return unsupported({"unresolved local entries are outside the native route", ""});
    Lowered l;
    l.ir = module->getString("ir")->str();
    l.effect = effects[n];
    if (const auto *trust = module->getArray("trust")) l.trust = *trust;
    lowering += since(phase);
    lowered.push_back(std::move(l));
  }
  if (auto *compiler = receipt.getObject("compiler")) (*compiler)["compiled_target"] = compiledTriple;
  timings["clang_audit_and_lowering"] = lowering;
  completed("admission_and_lowering");

  // Independent source correspondence, before the kernel (the qualified route's
  // order): a separately parsed AST of the same snapshot bytes and arguments.
  phase = Clock::now();
  const auto sourceBytes = fs->bytes(*source);
  if (!sourceBytes) return unsupported({"the analysed source is not in the snapshot", "internal"});
  auto rowsFor = [&](size_t n) {
    llvm::json::Array rows;
    for (const auto &row : normalized) {
      const auto *r = row.getAsObject();
      const auto f = r ? r->getString("function") : std::nullopt;
      if (composing && r && f && *f == o.functions[1 - n] && o.functions[1 - n] != o.functions[n]) continue;
      if (!inUnitOf(r, o.functions[n])) continue;
      rows.push_back(row);
    }
    return rows;
  };
  auto rowOf = [&](const std::string &function) -> llvm::json::Object {
    for (const auto &row : normalized)
      if (const auto *r = row.getAsObject(); r && r->getString("function") == llvm::StringRef(function)) return *r;
    return {};
  };
  std::optional<Refusal> correspondenceRefusal;
  bool parsedCorrespondence = false;  // the library ran on its own parse
  llvm::json::Object traces, compositionBinding;
  double correspondenceParse = 0, correspondenceCheck = 0;
  const auto parseStarted = Clock::now();
  {
    auto syntax = args;
    syntax.push_back("-fsyntax-only");
    syntax.push_back(*source);
    auto parsed = compile(syntax, std::make_unique<CorrespondenceAction>([&](ASTContext &ctx, const Preprocessor &pp) {
      correspondenceParse = since(parseStarted);
      parsedCorrespondence = true;
      const auto checkStarted = Clock::now();
      crust::correspondence::Session session(ctx, *sourceBytes, &pp);
      for (size_t n = 0; n < lowered.size() && !correspondenceRefusal; ++n) {
        llvm::json::Object trace;
        auto outcome = session.check(o.functions[n], lowered[n].ir, rowsFor(n), sha(*sourceBytes),
                                     o.tracePath.empty() ? nullptr : &trace, bindings.empty() ? nullptr : &bindings);
        if (!o.tracePath.empty()) traces[o.functions[n]] = std::move(trace);
        if (outcome.refusal) {
          correspondenceRefusal = Refusal{outcome.refusal->structural
                                              ? "source correspondence refused the input's structure"
                                              : outcome.refusal->message, ""};
          break;
        }
        lowered[n].correspondence = std::move(*outcome.result);
        if (lowered[n].effect == "consumed_record" || lowered[n].effect == "borrowed_record") {
          std::vector<std::string> trust;
          for (const auto &t : lowered[n].trust)
            if (auto s = t.getAsString()) trust.push_back(s->str());
          std::sort(trust.begin(), trust.end());
          const auto row = rowOf(o.functions[n]);
          const auto *entry = row.getObject("parameter");
          const auto *record = lowered[n].correspondence.getAsObject()->getObject(lowered[n].effect);
          const auto bytes = record ? record->getInteger("record_bytes") : std::nullopt;
          auto premises = entry && bytes ? session.premises(o.functions[n], trust, *entry, *bytes)
                                         : crust::correspondence::Premises{{}, std::string("structural")};
          if (premises.refusal) {
            correspondenceRefusal = Refusal{*premises.refusal, ""};
            break;
          }
          lowered[n].premises = std::move(premises.lines);
          if (entry && entry->getObject("interface"))
            lowered[n].interfaceEvidence = interfaceEvidence(ctx, row, o.functions[n], fs->digests);
        }
      }
      if (composing && !correspondenceRefusal) {
        auto binding = closing
            ? crust::correspondence::closureBinding(session, rowOf(o.functions[0]), lowered[0].ir,
                                                    rowOf(o.functions[1]), lowered[1].ir, normalized)
            : crust::correspondence::compositionBinding(session, rowOf(o.functions[0]), lowered[0].ir,
                                                        rowOf(o.functions[1]), lowered[1].ir, normalized);
        if (binding.refusal) correspondenceRefusal = Refusal{binding.refusal->message, ""};
        else compositionBinding = std::move(*binding.result->getAsObject());
      }
      correspondenceCheck = since(checkStarted);
    }), fs);
    if (!fs->refusal.empty()) return unsupported({fs->refusal, "infrastructure"});
    if (!parsed.ok) return unsupported({"Clang rejected the correspondence parse: " + parsed.diagnostics.substr(0, 2048), ""});
  }
  // Fail closed: without a completed correspondence for every function (and the
  // binding, when composing), no kernel verdict is sought.
  if (!correspondenceRefusal) {
    bool complete = parsedCorrespondence && (!composing || !compositionBinding.empty());
    for (const auto &l : lowered) complete = complete && l.correspondence.getAsObject();
    if (!complete) return unsupported({"source correspondence did not complete", "internal"});
    completed("source_correspondence");
    if (composing) completed("composition_binding");
  }
  if (!correspondenceRefusal && parsedCorrespondence)
    (*receipt.getObject("assurance"))["source_correspondence"] =
        "independent native source correspondence performed (crust_correspondence, separate parse of the same snapshot)";
  else if (correspondenceRefusal)
    (*receipt.getObject("assurance"))["source_correspondence"] =
        "independent native source correspondence performed: refused";
  timings["correspondence_parse"] = correspondenceParse;
  timings["correspondence_check"] = correspondenceCheck;
  if (!o.tracePath.empty()) {
    std::ofstream out(o.tracePath, std::ios::binary);
    out << llvm::formatv("{0}", llvm::json::Value(std::move(traces))).str();
  }
  if (correspondenceRefusal) {
    // Admission refusal: no kernel verdict is sought, as in the qualified route.
    llvm::json::Object dependencies;
    for (const auto &[path, digest] : fs->digests) dependencies[path] = digest;
    receipt["dependencies"] = std::move(dependencies);
    return unsupported(*correspondenceRefusal);
  }

  // L3c: the bounded cross-TU binding. Each provider a dispatch names is pinned by the caller's contract
  // (function, linkage, its unit's content digest, its graph's digest) and supplied by --provider; it is
  // verified in its own unit by this route, under exactly this configuration, as a separate invocation.
  // Its receipt must match the pins, this compiler and profile; the container and interface base must be
  // declared by the same header (path and content) in both units, outside both main files; the slot's
  // canonical type and calling convention must be the definition's; the configured layout and interface
  // table rows must agree. Only then is its graph embedded for the kernel. No name is resolved in any other
  // scope: a static provider is the definition in its pinned unit.
  llvm::json::Array dispatchProviders;
  std::vector<std::string> inheritedPremises;  // M1: the direct callees' propagated premises, instantiated
  llvm::json::Array dependencyTree;  // M1: the expanded tree, preorder: depth, id, definition identity, pins
  if (!composing && !lowered.empty()) {
    auto &l = lowered[0];
    std::set<int64_t> ids;
    std::map<int64_t, std::string> slotOf;  // provider id -> the slot name bound to it by E11
    {
      std::istringstream in(l.ir);
      for (std::string text; std::getline(in, text);) {
        std::istringstream words(text);
        std::string op, slot, recv, id;
        if (words >> op >> slot >> recv >> id && op == "dispatch") ids.insert(std::stoll(id));
        else if (op == "call" || op == "call_nullable") ids.insert(std::stoll(recv));  // M1, M1.2: the third word is the id
      }
    }
    const auto row = rowOf(o.functions[0]);
    const auto *param = row.getObject("parameter");
    const auto *iface = param ? param->getObject("interface") : nullptr;
    // M1: the direct callees' pins (`calls`), beside the interface providers' pins.
    std::map<int64_t, const llvm::json::Object *> callPins;
    if (const auto *calls = param ? param->getArray("calls") : nullptr)
      for (const auto &c : *calls)
        if (const auto *q = c.getAsObject(); q && q->getInteger("id")) callPins[*q->getInteger("id")] = q;
    bool anyInterface = false;
    for (const auto id : ids) anyInterface = anyInterface || !callPins.count(id);
    if (anyInterface && (!iface || !iface->getArray("providers")))
      return unsupported({"a dispatch provider is not pinned by the caller's contract", ""});
    if (iface)
      if (const auto *slots = iface->getObject("slots"))
        for (const auto &kv : *slots) slotOf[*kv.second.getAsInteger()] = kv.first.str();
    // M1: the dependency structure, from the supplied contracts, before any verification: each node a
    // definition identity (its unit's content digest, the function, its linkage; never a path,
    // contract, graph, receipt or configuration digest). Refused: a dependency cycle (a node whose identity is on
    // its ancestor chain), an id naming two functions, a missing unit, more than depth 3 or 16 embedded graph
    // occurrences (the structure expanded into a tree, a repeated dependency counted per occurrence).
    auto depsOf = [&](const std::string &fn) {
      std::vector<std::tuple<int64_t, std::string, std::string>> deps;  // id, function, linkage
      const auto r = rowOf(fn);
      const auto *pp = r.getObject("parameter");
      if (const auto *ifc = pp ? pp->getObject("interface") : nullptr)
        if (const auto *pins = ifc->getArray("providers"))
          for (const auto &x : *pins)
            if (const auto *q = x.getAsObject(); q && q->getInteger("id") && q->getString("function"))
              deps.emplace_back(*q->getInteger("id"), q->getString("function")->str(),
                                q->getString("linkage") ? q->getString("linkage")->str() : std::string());
      if (const auto *calls = pp ? pp->getArray("calls") : nullptr)
        for (const auto &x : *calls)
          if (const auto *q = x.getAsObject(); q && q->getInteger("id") && q->getString("function"))
            deps.emplace_back(*q->getInteger("id"), q->getString("function")->str(),
                              q->getString("linkage") ? q->getString("linkage")->str() : std::string());
      return deps;
    };
    // M1.1: the run's verification configuration, one for every node: every dependency is verified with exactly
    // these options (the child invocations below), and binding check 5 compares each receipt's effective
    // configuration with the caller's. A definition's lowered semantics under it is pinned by its verified graph.
    std::string configuration = "target=" + o.target.value_or("") + "\n";
    for (const auto &i : o.includes) configuration += "I=" + i + "\n";
    for (const auto &d : o.defines) configuration += "D=" + d + "\n";
    for (const auto &x : o.systems) configuration += "system=" + x + "\n";
    for (const auto &c : o.cflags) configuration += "cflag=" + c + "\n";
    const std::string configurationDigest = sha(configuration);
    auto identityOf = [&](const std::string &unit, const std::string &fn, const std::string &linkage) {
      const auto bytes = readFile(unit, 64u * 1024u * 1024u);
      // the unit by content (a copy at another path is the same unit), the configuration, the function, linkage
      return (bytes ? sha(*bytes) : std::string("unreadable:") + unit) + "|" + configurationDigest + "|" + fn + "|" +
             linkage;
    };
    std::map<int64_t, std::string> idFunction;
    size_t occurrences = 0;
    auto pinsOf = [&](const std::string &fn, int64_t id) {
      llvm::json::Object pins;
      const auto r = rowOf(fn);
      const auto *pp = r.getObject("parameter");
      auto scan = [&](const llvm::json::Array *a) {
        if (a)
          for (const auto &x : *a)
            if (const auto *q = x.getAsObject(); q && q->getInteger("id") == id)
              for (const char *k : {"source_sha256", "graph_sha256", "contract_sha256"})
                if (auto v = q->getString(k)) pins[k] = v->str();
      };
      if (const auto *ifc = pp ? pp->getObject("interface") : nullptr) scan(ifc->getArray("providers"));
      scan(pp ? pp->getArray("calls") : nullptr);
      return pins;
    };
    std::set<int64_t> treeIds;
    std::optional<Refusal> treeRefusal;
    std::function<void(const std::string &, size_t, std::vector<std::string> &)> walk =
        [&](const std::string &fn, size_t depth, std::vector<std::string> &ancestors) {
          for (const auto &[id, dep, linkage] : depsOf(fn)) {
            if (treeRefusal) return;
            if (idFunction.count(id) && idFunction.at(id) != dep) {
              treeRefusal = Refusal{"dependency id " + std::to_string(id) + " names two functions", ""};
              return;
            }
            idFunction[id] = dep;
            treeIds.insert(id);
            if (depth + 1 > 3 || ++occurrences > 16) {
              treeRefusal = Refusal{"dependency limit: depth 3 and 16 embedded graphs (no dependency verified)", ""};
              return;
            }
            if (!o.providers.count(id)) {
              treeRefusal = Refusal{"no translation unit supplied for dispatch provider " + std::to_string(id), "configuration"};
              return;
            }
            const auto unit = realPath(o.providers.at(id));
            const auto identity = identityOf(unit.value_or(o.providers.at(id)), dep, linkage);
            if (std::find(ancestors.begin(), ancestors.end(), identity) != ancestors.end()) {
              treeRefusal = Refusal{"dependency cycle: " + dep + " is its own dependency (by definition identity)", ""};
              return;
            }
            {
              const auto bytes = readFile(unit.value_or(o.providers.at(id)), 64u * 1024u * 1024u);
              dependencyTree.push_back(llvm::json::Object{
                  {"depth", int64_t(depth + 1)}, {"id", id}, {"function", dep}, {"linkage", linkage},
                  {"unit", unit.value_or(o.providers.at(id))}, {"unit_sha256", bytes ? sha(*bytes) : std::string()},
                  {"pinned_by", fn}, {"pins", pinsOf(fn, id)}});
            }
            ancestors.push_back(identity);
            walk(dep, depth + 1, ancestors);
            ancestors.pop_back();
          }
        };
    {
      const auto rootRow = rowOf(o.functions[0]);
      const std::string rootLinkage = rootRow.getString("linkage") ? rootRow.getString("linkage")->str() : "";
      std::vector<std::string> ancestors{identityOf(*source, o.functions[0], rootLinkage)};
      const auto rootBytes = readFile(*source, 64u * 1024u * 1024u);
      dependencyTree.push_back(llvm::json::Object{{"depth", int64_t(0)}, {"function", o.functions[0]},
                                                  {"linkage", rootLinkage}, {"unit", *source},
                                                  {"unit_sha256", rootBytes ? sha(*rootBytes) : std::string()}});
      walk(o.functions[0], 0, ancestors);
    }
    if (treeRefusal) return unsupported(*treeRefusal);
    for (const auto &[id, path] : o.providers)
      if (!ids.count(id) && !treeIds.count(id))
        return unsupported({"--provider " + std::to_string(id) + " is not dispatched by the caller", "configuration"});
    std::string embedded;
    for (const auto id : ids) {
      const llvm::json::Object *pin = nullptr;
      const bool direct = callPins.count(id) > 0;
      if (direct) pin = callPins.at(id);
      else
        for (const auto &p : *iface->getArray("providers"))
          if (const auto *q = p.getAsObject(); q && q->getInteger("id") == id) pin = q;
      if (!pin) return unsupported({"dispatch provider " + std::to_string(id) + " is not pinned by the caller's contract", ""});
      if (!o.providers.count(id))
        return unsupported({"no translation unit supplied for dispatch provider " + std::to_string(id), "configuration"});
      const auto providerSource = realPath(o.providers.at(id));
      if (!providerSource) return unsupported({"cannot resolve provider source file", "configuration"});
      const std::string function = pin->getString("function")->str();
      // The provider's own verification: this executable, this configuration, the same contracts.
      const auto self = llvm::sys::fs::getMainExecutable(argv[0], reinterpret_cast<void *>(&runNativeRoute));
      std::vector<std::string> call{self, "verify", "--function", function, "--contracts", o.contracts};
      for (const auto &i : o.includes) call.insert(call.end(), {"-I", i});
      for (const auto &d : o.defines) call.insert(call.end(), {"-D", d});
      for (const auto &x : o.systems) call.insert(call.end(), {"--system", x});
      for (const auto &c : o.cflags) call.insert(call.end(), {"--cflag", c});
      if (o.target) call.insert(call.end(), {"--target", *o.target});
      // M1: the callee's own dependencies' units (its subtree), and nothing else
      {
        std::set<int64_t> sub;
        std::function<void(const std::string &)> collect = [&](const std::string &fn) {
          for (const auto &[cid, dep, linkage] : depsOf(fn))
            if (sub.insert(cid).second) collect(dep);
        };
        collect(function);
        for (const auto cid : sub)
          if (o.providers.count(cid)) call.insert(call.end(), {"--provider", std::to_string(cid) + "=" + o.providers.at(cid)});
      }
      call.push_back(*providerSource);
      std::vector<llvm::StringRef> callArgs(call.begin(), call.end());
      const std::string out = (scratch + "/provider-" + std::to_string(id) + ".json").str();
      const std::optional<llvm::StringRef> redirects[] = {std::nullopt, llvm::StringRef(out), llvm::StringRef("/dev/null")};
      const int code = llvm::sys::ExecuteAndWait(self, callArgs, std::nullopt, redirects, 3600);
      auto text = readFile(out, 256u * 1024u * 1024u);
      auto value = text ? llvm::json::parse(*text) : llvm::Expected<llvm::json::Value>(llvm::createStringError("missing"));
      if (!value) {
        llvm::consumeError(value.takeError());
        return unsupported({"dispatch provider " + std::to_string(id) + " produced no receipt", "infrastructure"});
      }
      const auto *r = value->getAsObject();
      auto str = [&](const llvm::json::Object *o_, const char *k) {
        const auto v = o_ ? o_->getString(k) : std::nullopt;
        return v ? v->str() : std::string();
      };
      const auto pinned = [&](const char *k) { return pin->getString(k) ? pin->getString(k)->str() : std::string(); };
      std::vector<std::string> checks;
      auto bindingNeed = [&](bool ok, const std::string &check) -> std::optional<Refusal> {
        if (!ok) return Refusal{"cross-TU binding of provider " + std::to_string(id) + ": " + check, ""};
        checks.push_back(check);
        return std::nullopt;
      };
      const std::string status = str(r, "status");
      if (code != 0 || status != "native_verified")
        return unsupported({"dispatch provider " + std::to_string(id) + " is not verified in its own translation unit: " +
                                (status.empty() ? std::string("no status") : status + " " + str(r, "reason")), ""});
      const auto *pe = r->getObject("interface_binding");
      const auto &ce = l.interfaceEvidence;
      auto fieldOf = [](const llvm::json::Object *o_, const char *k) {
        return o_ ? o_->getObject(k) : nullptr;
      };
      auto same = [](const llvm::json::Object *a, const llvm::json::Object *b) {
        return a && b && llvm::json::Value(llvm::json::Object(*a)) == llvm::json::Value(llvm::json::Object(*b));
      };
      auto header = [&](const llvm::json::Object *a, const llvm::json::Object *b) {
        return a && b && a->getString("name") == b->getString("name") && a->getString("file") == b->getString("file") &&
               a->getString("sha256") == b->getString("sha256") && !a->getString("sha256")->empty() &&
               a->getBoolean("in_main_file") == std::optional<bool>(false) &&
               b->getBoolean("in_main_file") == std::optional<bool>(false) && *a->getString("file") != *source &&
               *a->getString("file") != *providerSource;
      };
      const auto *definition = fieldOf(pe, "definition");
      const auto *slotFacts = fieldOf(fieldOf(&ce, "base"), "slots");
      const auto *slot = slotOf.count(id) && slotFacts ? slotFacts->getObject(slotOf.at(id)) : nullptr;
      // M1: a direct callee's type and convention as the caller's unit declares it (in place of a slot's)
      const auto *calleeFacts = fieldOf(&ce, "callees");
      const auto *callee = direct && calleeFacts ? calleeFacts->getObject(function) : nullptr;
      std::string providerIr, providerKernel;
      if (const auto *lw = r->getObject("lowering"))
        providerIr = str(lw, "ir");
      // M1: a callee with dependencies of its own is embedded with them: its receipt's kernel graph (whose digest
      // it reports and which, its embedded blocks removed, is its pinned verified graph); a leaf as its graph.
      providerKernel = providerIr;
      if (r->get("kernel_ir")) {
        const auto k = str(r, "kernel_ir");
        std::string flat;
        {
          std::istringstream in(k);
          unsigned depth = 0;
          for (std::string t; std::getline(in, t);) {
            if (t.rfind("provider ", 0) == 0) { ++depth; continue; }
            if (t == "end_provider" && depth) { --depth; continue; }
            if (!depth) flat += t + "\n";
          }
        }
        if (sha(k) != str(r, "kernel_graph_sha256") || flat != providerIr + (providerIr.empty() || providerIr.back() == '\n' ? "" : "\n"))
          return unsupported({"provider " + std::to_string(id) + "'s embedded graph is not its verified graph with its dependencies", ""});
        providerKernel = k;
      }
      auto rowsOf = [](const std::string &ir, const char *head) {
        std::vector<std::string> rows;
        std::istringstream in(ir);
        for (std::string text; std::getline(in, text);)
          if (llvm::StringRef(text).starts_with(std::string(head) + " ")) rows.push_back(text);
        return rows;
      };
      std::optional<Refusal> refused;
      using Check = std::function<std::optional<Refusal>()>;
      for (const Check &check : std::vector<Check>{
               Check([&] { return bindingNeed(str(r, "function") == function,
                   "the receipt is of the pinned function " + function); }),
               [&] { return bindingNeed(realPath(str(r, "source")) == providerSource && !str(r, "source_sha256").empty() &&
                                            str(r, "source_sha256") == pinned("source_sha256"),
                   "its unit is the pinned one (content sha256 " + pinned("source_sha256") + ")"); },
               [&] { return bindingNeed(str(r, "graph_sha256") == pinned("graph_sha256"),
                   "its verified graph is the pinned qualified one (sha256 " + pinned("graph_sha256") + ")"); },
               [&] { return bindingNeed(!str(r, "effective_contracts_sha256").empty() &&
                                            str(r, "effective_contracts_sha256") == pinned("contract_sha256"),
                   "its effective contract is the pinned one (unit-scoped rows, sha256 " + pinned("contract_sha256") + ")"); },
               [&] { return bindingNeed(same(r->getObject("compiler"), receipt.getObject("compiler")) &&
                                            same(r->getObject("profile"), receipt.getObject("profile")),
                   "the same compiler identity and effective preprocessing configuration"); },
               [&] { return bindingNeed(definition && str(definition, "function") == function &&
                                            definition->getBoolean("in_main_file") == std::optional<bool>(true) &&
                                            str(definition, "file") == *providerSource &&
                                            str(definition, "linkage") == pinned("linkage"),
                   "its definition is in its own unit with the pinned linkage (" + pinned("linkage") + ")"); },
               [&] { return bindingNeed(header(fieldOf(&ce, "container"), fieldOf(pe, "container")) &&
                                            header(fieldOf(&ce, "base"), fieldOf(pe, "base")) &&
                                            same(fieldOf(fieldOf(&ce, "base"), "slots"), fieldOf(fieldOf(pe, "base"), "slots")),
                   "the container and its interface base are declared by one shared header, the same path and "
                   "content in both units, outside both main files"); },
               [&] { return direct
                   ? bindingNeed(callee && definition && str(callee, "type") == str(definition, "type") &&
                                     callee->getInteger("calling_convention") == definition->getInteger("calling_convention") &&
                                     definition->getBoolean("variadic") == std::optional<bool>(false),
                                 "the call's canonical callee type and calling convention are the definition's")
                   : bindingNeed(slot && definition && str(slot, "type") == str(definition, "type") &&
                                     slot->getInteger("calling_convention") == definition->getInteger("calling_convention") &&
                                     definition->getBoolean("variadic") == std::optional<bool>(false),
                                 "the slot's canonical type and calling convention are the definition's"); },
               [&] { return bindingNeed(!providerIr.empty() && rowsOf(providerIr, "typed_record") == rowsOf(l.ir, "typed_record") &&
                                            rowsOf(providerIr, "integer_record") == rowsOf(l.ir, "integer_record") &&
                                            rowsOf(providerIr, "interface_table") == rowsOf(l.ir, "interface_table"),
                   "the configured record layout and interface table agree"); }}) {
        if ((refused = check())) break;
      }
      if (refused) return unsupported(*refused);
      // M1: a direct callee's contract (from the supplied contracts, the content its pinned effective digest covers)
      // composed with the caller's: the same record, the caller's path from the call's level, its member writes
      // declared by the caller; then every premise of its receipt discharged (with its reason) or propagated.
      llvm::json::Array premiseRecord;
      if (direct) {
        const llvm::json::Object *calleeParam = nullptr;
        for (const auto &row : normalized)
          if (const auto *q = row.getAsObject(); q && q->getString("function") == llvm::StringRef(function) &&
                                                 (q->getString("effect") == llvm::StringRef("borrowed_record") ||
                                                  q->getString("effect") == llvm::StringRef("consumed_record")))
            calleeParam = q->getObject("parameter");
        const auto level = static_cast<size_t>(*pin->getInteger("argument"));
        const auto *callerPath = param ? param->getObject("path") : nullptr;
        const auto *callerSteps = callerPath ? callerPath->getArray("steps") : nullptr;
        const auto *calleePath = calleeParam ? calleeParam->getObject("path") : nullptr;
        const auto *calleeSteps = calleePath ? calleePath->getArray("steps") : nullptr;
        llvm::json::Array suffix;
        if (callerSteps)
          for (size_t k = level; k < callerSteps->size(); ++k) suffix.push_back((*callerSteps)[k]);
        const llvm::json::Array noSteps;
        bool writesDeclared = calleeParam != nullptr;
        if (const auto *ws = calleeParam ? calleeParam->getArray("accesses") : nullptr)
          for (const auto &a : *ws) {
            const auto *x = a.getAsObject();
            if (!x || x->getString("access") != llvm::StringRef("write")) continue;
            llvm::json::Object want(*x);
            want["level"] = *x->getInteger("level") + static_cast<int64_t>(level);
            bool found = false;
            if (const auto *mine = param ? param->getArray("accesses") : nullptr)
              for (const auto &b : *mine) found = found || b == llvm::json::Value(llvm::json::Object(want));
            writesDeclared = writesDeclared && found;
          }
        for (const Check &check : std::vector<Check>{
                 Check([&] { return bindingNeed(calleeParam && param && calleeParam->getString("container") == param->getString("container") &&
                                                    calleeParam->getString("first_member") == param->getString("first_member"),
                     "the callee's record is the caller's (container and first member)"); }),
                 [&] { return bindingNeed(llvm::json::Value(llvm::json::Array(calleeSteps ? *calleeSteps : noSteps)) ==
                                              llvm::json::Value(std::move(suffix)),
                     "the callee's access path is the caller's path from the call's level"); },
                 [&] { return bindingNeed(writesDeclared,
                     "every member write of the callee is declared by the caller at the composed level"); }}) {
          if ((refused = check())) break;
        }
        if (refused) return unsupported(*refused);
        // M1.2: the call's nullable-entry declaration is the callee's (its path's nullable receiver); checked, and
        // recorded, only where either is nullable (historical bindings unchanged)
        const bool pinNullable = pin->getBoolean("nullable").value_or(false);
        const bool calleeNullable = calleePath && calleePath->getBoolean("nullable").value_or(false);
        if (pinNullable || calleeNullable)
          if ((refused = bindingNeed(pinNullable == calleeNullable,
                                     "the call's nullable-entry declaration is the callee's")))
            return unsupported(*refused);
        std::set<std::string> callerRows;
        for (const auto &t : l.trust) if (auto s_ = t.getAsString()) callerRows.insert(s_->str());
        callerRows.insert("no external interference with tracked allocations");
        std::vector<std::string> calleeRows;
        if (const auto *rows = r->getArray("trusted_premises"))
          for (const auto &rowValue : *rows) calleeRows.push_back(rowValue.getAsString() ? rowValue.getAsString()->str() : "");
        if (auto refused = classifyCalleePremises(calleeRows, callerRows, function, id, level, premiseRecord,
                                                  inheritedPremises, pinNullable))
          return unsupported(*refused);
      }
      embedded += "provider " + std::to_string(id) + (direct ? " direct" : "") + "\n" + providerKernel + (providerKernel.empty() || providerKernel.back() == '\n' ? "" : "\n") +
                  "end_provider\n";
      llvm::json::Array checked;
      for (const auto &c : checks) checked.push_back(c);
      dispatchProviders.push_back(llvm::json::Object{
          {"id", id},
          {"slot", direct ? llvm::json::Value(nullptr) : llvm::json::Value(slotOf.count(id) ? slotOf.at(id) : "")},
          {"function", function},
          {"linkage", pinned("linkage")}, {"source", *providerSource}, {"source_sha256", str(r, "source_sha256")},
          {"graph_sha256", str(r, "graph_sha256")}, {"contracts_sha256", str(r, "contracts_sha256")},
          {"effective_contracts_sha256", str(r, "effective_contracts_sha256")},
          {"status", status}, {"binding", std::move(checked)},
          {"kind", direct ? "direct" : "interface"}, {"premises", std::move(premiseRecord)},
          {"provenance", direct ? "a direct call of the pinned definition (its identity bound by the nine checks); the "
                                  "callee's own verification is mechanically established in its unit"
                                : "the slot's binding to this provider is the E11 entry premise (imported), not established here; "
                                  "the provider's own verification is mechanically established in its unit"}});
    }
    if (!embedded.empty()) {
      const auto at = l.ir.find("\nblock 0\n");
      if (at == std::string::npos) return unsupported({"caller graph has no first block", "internal"});
      l.kernelIr = l.ir.substr(0, at + 1) + embedded + l.ir.substr(at + 1);
    }
  }
  if (!dispatchProviders.empty()) completed("dispatch_binding");

  // The serialized graphs, re-read and checked by the linked kernel.
  phase = Clock::now();
  for (auto &l : lowered) {
    std::istringstream in(l.kernelIr.empty() ? l.ir : l.kernelIr);
    auto parsedGraph = crust::parse(in, l.program);
    if (parsedGraph.code.empty()) parsedGraph = crust::checkInstructionForms(l.program);
    l.kernel = parsedGraph.code.empty() ? crust::verify(l.program) : parsedGraph;
  }
  kernel = since(phase);
  (*receipt.getObject("assurance"))["kernel"] = "native kernel verification performed";
  timings["kernel"] = kernel;

  // Receipt.
  phase = Clock::now();
  llvm::json::Object dependencies;
  for (const auto &[path, digest] : fs->digests) dependencies[path] = digest;
  receipt["source_sha256"] = fs->digests.count(*source) ? fs->digests.at(*source) : "";
  receipt["dependencies"] = std::move(dependencies);
  llvm::json::Array results;
  const crust::Result *failed = nullptr;
  for (size_t n = 0; n < lowered.size(); ++n) {
    auto &l = lowered[n];
    std::vector<std::string> trust;
    for (const auto &t : l.trust) if (auto s = t.getAsString()) trust.push_back(s->str());
    std::sort(trust.begin(), trust.end());
    if (l.effect == "consumed_record" || l.effect == "borrowed_record")
      trust = l.premises;  // the validated E1-E7 premises, as the qualified route
    llvm::json::Array premises, ensures;
    for (const auto &t : trust) premises.push_back(t);
    for (const auto &p : bindingPremises) premises.push_back(p);
    premises.push_back("no external interference with tracked allocations");
    if (n == 0)
      for (const auto &p : inheritedPremises) premises.push_back(p);  // M1: never discharged here; never promoted
    const bool sharedReceiver = l.program.receiver == crust::ReceiverMode::Shared;
    bool directRecord = false;  // DC1/DC2
    if (l.effect == "borrowed_record")
      if (const auto *pm = rowOf(o.functions[n]).getObject("parameter"))
        directRecord = pm->getString("designation") == llvm::StringRef("direct");
    for (unsigned k = 0; ensuresFor(l.effect, k, sharedReceiver, directRecord); ++k)
      ensures.push_back(std::string(directRecord && l.program.entryRootNullable && k < 3 ?
          "For a live receiver, " : "") + ensuresFor(l.effect, k, sharedReceiver, directRecord));
    if (directRecord && l.program.entryRootNullable)
      ensures.push_back("A null receiver returns 0 without reading any record member");
    if (l.effect == "borrowed_record") {
      const auto contractRow = rowOf(o.functions[n]);  // M4: the declared exit obligations
      if (const auto *entry = contractRow.getObject("parameter"))
        for (const auto &line : crust::correspondence::exitEnsures(*entry)) ensures.push_back(line);
    }
    if (!l.kernelIr.empty()) ensures.push_back("each dispatch is applied through its bound provider's summary, derived from the provider's verified normal returns in its own unit: every normal-return outcome is covered; no termination of the provider, no abnormal exit, and no equality between invocations is claimed or assumed");  // L3c
    llvm::json::Object row{{"function", o.functions[n]}, {"effect", l.effect},
                           {"lowering", llvm::json::Object{{"ir", l.ir}, {"trust", llvm::json::Array(l.trust)}}},
                           {"graph_sha256", sha(l.ir)}, {"trusted_premises", std::move(premises)},
                           {"source_correspondence", l.correspondence}};
    if (!l.interfaceEvidence.empty()) row["interface_binding"] = llvm::json::Object(l.interfaceEvidence);
    if (!l.kernelIr.empty()) {
      row["kernel_graph_sha256"] = sha(l.kernelIr);
      row["kernel_ir"] = l.kernelIr;  // M1: the verified graph with its embedded dependencies (a caller embeds it)
      row["dependency_tree"] = llvm::json::Array(dependencyTree);
      row["dispatch_providers"] = llvm::json::Array(dispatchProviders);
    }
    if (l.kernel.code.empty() && l.program.scalarSignatureBits) {
      row["ownership"] = "native-invocation-checked";
      row["ensures"] = std::move(ensures);
    } else {
      row["kernel"] = l.kernel.code + " " + std::to_string(l.kernel.line) + " " + l.kernel.message;
      if (!failed) failed = &l.kernel;
    }
    results.push_back(std::move(row));
  }
  if (!composing) {
    auto row = std::move(*results[0].getAsObject());
    for (auto &kv : row) receipt[kv.first] = std::move(kv.second);
  } else receipt["providers"] = std::move(results);
  if (composing) receipt[closing ? "closure_binding" : "composition_binding"] = std::move(compositionBinding);
  timings["receipt"] = since(phase);
  if (failed) {
    const Refusal r{failed->code + " " + std::to_string(failed->line) + " " + failed->message, ""};
    return failed->code.rfind("CR9", 0) == 0 ? unsupported(r) : finish("rejected", 1, &r);
  }
  completed("kernel");
  if (composing) {
    // Abstract composition of the two lowered graphs (N1). Not source-bound: the
    // independent composition binding is part of N3.
    phase = Clock::now();
    std::string report;
    const auto composed = closing ? crust::closure(lowered[0].program, lowered[1].program, report)
                                  : crust::compose(lowered[0].program, lowered[1].program, report);
    llvm::json::Array lines;
    std::istringstream text(report);
    for (std::string line; std::getline(text, line);) {
      auto value = llvm::json::parse(line);
      if (value) lines.push_back(std::move(*value));
      else llvm::consumeError(value.takeError());
    }
    receipt["composition"] = llvm::json::Object{
        {"scope", closing ? "native contract closure (L1): each producer return against the consumer's entry premises, "
                            "source-bound to one configured translation unit by the independent closure binding; "
                            "abstract: no call sequence, dispatch or lifecycle"
                          : "native composition, source-bound to one configured translation unit by the independent composition binding"},
        {"report", std::move(lines)}};
    timings["composition"] = since(phase);
    (*receipt.getObject("assurance"))["composition"] = "native composition performed (source-bound)";
    if (!composed.code.empty()) {
      const Refusal r{composed.code + " " + std::to_string(composed.line) + " " + composed.message, ""};
      return composed.code.rfind("CR9", 0) == 0 ? unsupported(r) : finish("rejected", 1, &r);
    }
    completed("composition");
  }

  // The gate: native_verified only when every required phase completed.
  std::vector<const char *> required{"configuration", "compiler_identity", "source_snapshot", "admission_and_lowering",
                                     "source_correspondence", "kernel"};
  if (composing) {
    required.push_back("composition_binding");
    required.push_back("composition");
  }
  if (anyDerived) required.push_back("alignment_binding");
  std::string missing;
  for (const char *name : required)
    if (phases.getString(name) != llvm::StringRef("completed")) missing += std::string(" ") + name;
  if (!missing.empty())
    return unsupported({"a required verification phase did not complete:" + missing, "internal"});
  const auto self = loadedPath(reinterpret_cast<const void *>(&compilerIdentity));
  const auto selfDigest = self.empty() ? std::nullopt : fileDigest(self);
  if (!selfDigest) return unsupported({"the executable's own identity cannot be read", "infrastructure"});
  receipt["evidence_class"] =
      "native_verified: verified by the N4-qualified configured native route (in-process Clang, configured lowering, "
      "independent native source correspondence, native kernel). No per-invocation Lean replay: soundness rests on the "
      "route's qualification against the Python/Lean reference, not on a Lean proof of this invocation or of the native "
      "implementation. The trusted premises are explicit. Eligible for production evidence only under the production "
      "evidence policy (source and contract provenance, scope classification, production qualification).";
  receipt["lean_replay"] = llvm::json::Object{{"performed", false}};
  receipt["engine_qualification"] =
      llvm::json::Object{{"route", "configured native route, qualified under N4 (standalone, macOS and Linux)"},
                         {"executable_sha256", *selfDigest},
                         {"note", "the receipt identifies the executable; its qualification is recorded in the "
                                  "qualification log, not established by this receipt"}};
  receipt["verdict"] = llvm::json::Object{
      {"kind", closing ? "source-bound abstract contract closure"
               : composing ? "source-bound abstract provider composition" : "individual provider verification"},
      {"not_established", llvm::json::Array{"verified direct C call sequence", "verified indirect dispatch",
                                            "complete production lifecycle"}}};
  return finish("native_verified", 0);
}

// `crust classify-premises FILE`: classifyCalleePremises alone, on {"premises", "caller_premises", "function",
// "id", "level"}; prints {"records", "inherited"} or {"refused"}. A qualification instrument: it verifies nothing.
int crust::frontend::classifyPremisesCommand(int argc, char **argv) {
  if (argc != 3) { llvm::errs() << "usage: crust classify-premises FILE\n"; return 2; }
  auto bytes = readFile(argv[2], 16u * 1024u * 1024u);
  if (!bytes) return 2;
  auto parsed = llvm::json::parse(*bytes);
  if (!parsed) { llvm::consumeError(parsed.takeError()); return 2; }
  const auto *o = parsed->getAsObject();
  if (!o || !o->getArray("premises") || !o->getArray("caller_premises") || !o->getString("function") ||
      !o->getInteger("id") || !o->getInteger("level")) return 2;
  std::vector<std::string> rows;
  for (const auto &v : *o->getArray("premises")) rows.push_back(v.getAsString() ? v.getAsString()->str() : "");
  std::set<std::string> callerRows;
  for (const auto &v : *o->getArray("caller_premises")) if (v.getAsString()) callerRows.insert(v.getAsString()->str());
  llvm::json::Array records;
  std::vector<std::string> inherited;
  const auto refused = classifyCalleePremises(rows, callerRows, o->getString("function")->str(), *o->getInteger("id"),
                                              *o->getInteger("level"), records, inherited);
  llvm::json::Object out;
  if (refused) out["refused"] = refused->message;
  else {
    out["records"] = std::move(records);
    llvm::json::Array inh;
    for (const auto &i : inherited) inh.push_back(i);
    out["inherited"] = std::move(inh);
  }
  llvm::outs() << llvm::json::Value(std::move(out)) << "\n";
  return refused ? 1 : 0;
}
