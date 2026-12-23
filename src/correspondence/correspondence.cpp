// Independent native source correspondence (N3). See correspondence.hpp.
//
// A line-for-line port of src/contracts/allocator_correspondence.py (check),
// record_members.py, entry_premises.py and composition_correspondence.py over
// Clang's JSON AST of a separately parsed translation unit. The order in which
// obligations are evaluated is the Python checker's, so that both can emit the
// same per-obligation trace. Layout facts that the Python checker obtains from
// separate probe compilations are taken from this library's own ASTContext,
// under the same spelling restrictions.
#include "correspondence.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/MacroInfo.h"
#include "clang/Lex/Preprocessor.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/SHA256.h"
#include "llvm/Support/raw_ostream.h"
#include <sstream>
#include <algorithm>
#include <functional>
#include <map>
#include <regex>
#include <set>

namespace crust::correspondence {
namespace {
using llvm::json::Array;
using llvm::json::Object;
using llvm::json::Value;

// ------------------------------------------------------------- refusals

struct Structural {};
struct Explicit {
  std::string message;
};
struct MoreChoices {};
[[noreturn]] void structural() { throw Structural{}; }
[[noreturn]] void refuse(const std::string &m) { throw Explicit{m}; }

// ------------------------------------------------- Python-like values (V)

struct V {
  // Big: a Python integer outside int64, kept exactly as its canonical decimal in `s`.
  enum Kind { Null, Bool, Int, Str, List, Big } kind = Null;
  bool b = false;
  int64_t i = 0;
  std::string s;
  std::vector<V> l;
  V() = default;
  V(std::nullptr_t) {}
  V(bool v) : kind(Bool), b(v) {}
  V(int v) : kind(Int), i(v) {}
  V(int64_t v) : kind(Int), i(v) {}
  V(unsigned v) : kind(Int), i(v) {}
  V(size_t v) : kind(Int), i(static_cast<int64_t>(v)) {}
  V(const char *v) : kind(Str), s(v) {}
  V(std::string v) : kind(Str), s(std::move(v)) {}
  V(std::initializer_list<V> v) : kind(List), l(v) {}
  static V list(std::vector<V> v) {
    V out;
    out.kind = List;
    out.l = std::move(v);
    return out;
  }
  bool isNull() const { return kind == Null; }
  bool isList() const { return kind == List; }
  bool numeric() const { return kind == Bool || kind == Int; }
  int64_t num() const { return kind == Bool ? int64_t(b) : i; }
  const V &operator[](size_t k) const {
    if (kind != List || k >= l.size()) structural();
    return l[k];
  }
  size_t size() const {
    if (kind != List) structural();
    return l.size();
  }
  // Python truthiness.
  bool truthy() const {
    switch (kind) {
    case Null: return false;
    case Bool: return b;
    case Int: return i != 0;
    case Str: return !s.empty();
    case List: return !l.empty();
    case Big: return true;
    }
    return false;
  }
};
bool operator==(const V &a, const V &b) {
  if (a.numeric() && b.numeric()) return a.num() == b.num();
  if (a.kind != b.kind) return false;
  switch (a.kind) {
  case V::Null: return true;
  case V::Str:
  case V::Big: return a.s == b.s;
  case V::List: return a.l == b.l;
  default: return false;
  }
}
bool operator!=(const V &a, const V &b) { return !(a == b); }
V slice(const V &v, size_t from) {
  if (!v.isList()) structural();
  std::vector<V> out;
  for (size_t k = from; k < v.l.size(); ++k) out.push_back(v.l[k]);
  return V::list(std::move(out));
}
Value toJson(const V &v, const std::map<std::string, std::string> *names = nullptr) {
  switch (v.kind) {
  case V::Null: return nullptr;
  case V::Bool: return v.b;
  case V::Int: return v.i;
  case V::Str:
    if (names) {
      if (auto it = names->find(v.s); it != names->end()) return it->second;
    }
    return v.s;
  case V::List: {
    Array a;
    for (const auto &x : v.l) a.push_back(toJson(x, names));
    return a;
  }
  case V::Big: return "int:" + v.s;  // the trace's spelling of an integer outside int64 (both checkers)
  }
  return nullptr;
}

// An insertion-ordered map with V keys (Python dict semantics).
struct VMap {
  std::vector<std::pair<V, V>> items;
  V *find(const V &k) {
    for (auto &[key, value] : items)
      if (key == k) return &value;
    return nullptr;
  }
  const V *find(const V &k) const {
    for (const auto &[key, value] : items)
      if (key == k) return &value;
    return nullptr;
  }
  bool contains(const V &k) const { return find(k) != nullptr; }
  void set(const V &k, V v) {
    if (auto *p = find(k)) *p = std::move(v);
    else items.push_back({k, std::move(v)});
  }
  const V &at(const V &k) const {
    if (auto *p = find(k)) return *p;
    structural();
  }
  void erase(const V &k) {
    items.erase(std::remove_if(items.begin(), items.end(), [&](const auto &kv) { return kv.first == k; }), items.end());
  }
  size_t size() const { return items.size(); }
  bool hasValue(const V &v) const {
    for (const auto &kv : items)
      if (kv.second == v) return true;
    return false;
  }
};
struct VSet {
  std::vector<V> items;
  bool contains(const V &k) const { return std::find(items.begin(), items.end(), k) != items.end(); }
  void add(const V &k) {
    if (!contains(k)) items.push_back(k);
  }
  void discard(const V &k) { items.erase(std::remove(items.begin(), items.end(), k), items.end()); }
  size_t size() const { return items.size(); }
  bool empty() const { return items.empty(); }
};

// ----------------------------------------------------- JSON access (dict)

const Object &O(const Value &v) {
  const auto *o = v.getAsObject();
  if (!o) structural();
  return *o;
}
const Value &K(const Value &n, llvm::StringRef key) {
  const auto *v = O(n).get(key);
  if (!v) structural();
  return *v;
}
const Value *G(const Value &n, llvm::StringRef key) {
  const auto *o = n.getAsObject();
  return o ? o->get(key) : nullptr;
}
std::string S(const Value &v) {
  auto s = v.getAsString();
  if (!s) structural();
  return s->str();
}
std::string KS(const Value &n, llvm::StringRef key) { return S(K(n, key)); }
std::optional<std::string> GS(const Value &n, llvm::StringRef key) {
  const auto *v = G(n, key);
  if (!v) return std::nullopt;
  auto s = v->getAsString();
  if (!s) return std::nullopt;
  return s->str();
}
bool is(const Value &n, llvm::StringRef key, llvm::StringRef value) {
  auto s = GS(n, key);
  return s && *s == value;
}
bool truthyKey(const Value &n, llvm::StringRef key) {
  const auto *v = G(n, key);
  if (!v) return false;
  if (auto b = v->getAsBoolean()) return *b;
  if (auto s = v->getAsString()) return !s->empty();
  if (auto i = v->getAsInteger()) return *i != 0;
  return v->kind() != Value::Null;
}
const Array &A(const Value &v) {
  const auto *a = v.getAsArray();
  if (!a) structural();
  return *a;
}
const Array &inner(const Value &n) { return A(K(n, "inner")); }
const Array &innerOr(const Value &n) {
  static const Array none;
  const auto *v = G(n, "inner");
  if (!v) return none;
  return A(*v);
}
const Value &child(const Value &n) {
  const auto &in = inner(n);
  if (in.size() != 1) structural();
  return in[0];
}
std::string qual(const Value &n) { return KS(K(n, "type"), "qualType"); }
std::string kindOf(const Value &n) { return KS(n, "kind"); }
// Python int() of a string, over the graph reader's ASCII alphabet: an optional
// sign, then decimal digits with single underscores allowed between digits.
// Anything else is a ValueError (structural). The value is exact: integers
// outside int64 become V::Big.
V pyintV(llvm::StringRef text) {
  size_t k = 0;
  bool negative = false;
  if (!text.empty() && (text[0] == '-' || text[0] == '+')) negative = text[0] == '-', k = 1;
  std::string digits;
  bool lastDigit = false;
  for (; k < text.size(); ++k) {
    const char c = text[k];
    if (c >= '0' && c <= '9') digits += c, lastDigit = true;
    else if (c == '_' && lastDigit && k + 1 < text.size() && text[k + 1] >= '0' && text[k + 1] <= '9') lastDigit = false;
    else structural();
  }
  if (digits.empty()) structural();
  const auto first = digits.find_first_not_of('0');
  digits = first == std::string::npos ? "0" : digits.substr(first);
  // int64: |value| <= 9223372036854775807 (the minimum is representable too).
  static const std::string limit = "9223372036854775807";
  const bool fits = digits.size() < limit.size() || (digits.size() == limit.size() && digits <= limit) ||
                    (negative && digits == "9223372036854775808");
  if (!fits) {
    V big;
    big.kind = V::Big;
    big.s = (negative && digits != "0" ? "-" : "") + digits;
    return big;
  }
  if (negative && digits == "9223372036854775808") return V(INT64_MIN);
  const int64_t magnitude = std::stoll(digits);
  return V(negative ? -magnitude : magnitude);
}
// The same value, saturated to int64, for comparisons against small bounds
// (where saturation preserves every outcome).
int64_t saturate(const V &v) {
  if (v.kind == V::Big) return v.s[0] == '-' ? INT64_MIN : INT64_MAX;
  return v.num();
}
int64_t pyintStr(const std::string &s) { return saturate(pyintV(s)); }
// int() of a JSON AST value (a decimal string or a number).
V pyintJ(const Value &v) {
  if (auto i = v.getAsInteger()) return V(*i);
  auto s = v.getAsString();
  if (!s) structural();
  return pyintV(*s);
}
int64_t pyint(const Value &v) { return saturate(pyintJ(v)); }
const Value &strip(const Value &start, std::initializer_list<const char *> kinds = {}) {
  const Value *n = &start;
  for (;;) {
    bool more = kindOf(*n) == "ParenExpr";
    if (!more)
      if (auto cast = GS(*n, "castKind"))
        for (const char *k : kinds)
          if (*cast == k) more = true;
    if (!more) return *n;
    n = &child(*n);
  }
}

// M5 (allocator_correspondence.copy_call): a call of the C library's memcpy, or of its fortified form
// `__builtin___memcpy_chk(D, S, N, __builtin_object_size(...))` (the same copy, or an abort that never
// returns; the object-size operand is not evaluated).
// Structural equality of two AST nodes, ignoring node identities and source locations; a referenced
// declaration compares by its identity.
bool sameShape(const Value &a, const Value &b) {
  if (const auto *x = a.getAsObject()) {
    const auto *y = b.getAsObject();
    if (!y) return false;
    const auto relevant = [](const Object &o) {
      size_t n = 0;
      for (const auto &kv : o) if (kv.first != "id" && kv.first != "range" && kv.first != "loc") ++n;
      return n;
    };
    if (relevant(*x) != relevant(*y)) return false;
    for (const auto &kv : *x) {
      if (kv.first == "id" || kv.first == "range" || kv.first == "loc") continue;
      const Value *other = y->get(kv.first);
      if (!other) return false;
      if (kv.first == "referencedDecl") {
        const auto *l = kv.second.getAsObject(), *r = other->getAsObject();
        if (!l || !r || !l->get("id") || !r->get("id") || *l->get("id") != *r->get("id")) return false;
      } else if (!sameShape(kv.second, *other)) return false;
    }
    return true;
  }
  if (const auto *x = a.getAsArray()) {
    const auto *y = b.getAsArray();
    if (!y || x->size() != y->size()) return false;
    for (size_t i = 0; i < x->size(); ++i) if (!sameShape((*x)[i], (*y)[i])) return false;
    return true;
  }
  return a == b;
}
std::string calleeName(const Value &callee) {
  const Value *c = &callee;
  while ((kindOf(*c) == "ImplicitCastExpr" || kindOf(*c) == "ParenExpr") && G(*c, "inner")) c = &child(*c);
  if (kindOf(*c) != "DeclRefExpr" || !G(*c, "referencedDecl")) return "";
  const auto name = GS(K(*c, "referencedDecl"), "name");
  return name ? std::string(*name) : std::string();
}
bool copyCall(const Value &n) {
  if (kindOf(n) != "CallExpr" || !G(n, "inner")) return false;
  const auto *in = K(n, "inner").getAsArray();
  if (!in || in->empty()) return false;
  const auto name = calleeName((*in)[0]);
  if (name == "memcpy") return in->size() == 4;
  if (name != "__builtin___memcpy_chk" || in->size() != 5) return false;
  // Exactly the configured header's form: __builtin_object_size of the same destination expression, with
  // type 0 (allocator_correspondence.copy_call). Any other fortified form stays refused.
  const auto bare = [](const Value *x) {
    while ((kindOf(*x) == "ImplicitCastExpr" || kindOf(*x) == "ParenExpr") && G(*x, "inner")) x = &child(*x);
    return x;
  };
  const Value *size = bare(&(*in)[4]);
  if (kindOf(*size) != "CallExpr") return false;
  const auto *sizeIn = K(*size, "inner").getAsArray();
  if (!sizeIn || sizeIn->size() != 3 || calleeName((*sizeIn)[0]) != "__builtin_object_size") return false;
  const Value *kind = bare(&(*sizeIn)[2]);
  const auto literal = kindOf(*kind) == "IntegerLiteral" ? GS(*kind, "value") : std::nullopt;
  return literal && *literal == "0" && sameShape(*bare(&(*sizeIn)[1]), *bare(&(*in)[1]));
}

std::string sha(llvm::StringRef bytes) { return llvm::toHex(llvm::SHA256::hash(llvm::arrayRefFromStringRef(bytes)), true); }

// Python's str.split() and str.splitlines() over ASCII text (the reader refuses
// any other byte): the whitespace and line-break sets of Python's str type.
bool pySpace(char c) { return c == ' ' || (c >= '\t' && c <= '\r') || (c >= 0x1c && c <= 0x1f); }
bool pyLineBreak(char c) { return c == '\n' || c == '\r' || c == '\v' || c == '\f' || (c >= 0x1c && c <= 0x1e); }
std::vector<std::string> words(llvm::StringRef line) {
  std::vector<std::string> out;
  size_t k = 0;
  while (k < line.size()) {
    while (k < line.size() && pySpace(line[k])) ++k;
    size_t start = k;
    while (k < line.size() && !pySpace(line[k])) ++k;
    if (k > start) out.push_back(line.substr(start, k - start).str());
  }
  return out;
}
std::vector<llvm::StringRef> splitlines(llvm::StringRef text) {
  std::vector<llvm::StringRef> out;
  size_t start = 0, k = 0;
  while (k < text.size()) {
    if (!pyLineBreak(text[k])) {
      ++k;
      continue;
    }
    out.push_back(text.slice(start, k));
    k += (text[k] == '\r' && k + 1 < text.size() && text[k + 1] == '\n') ? 2 : 1;
    start = k;
  }
  if (start < text.size()) out.push_back(text.substr(start));
  return out;
}
V wordsV(const std::vector<std::string> &w, size_t from = 0) {
  std::vector<V> out;
  for (size_t k = from; k < w.size(); ++k) out.push_back(V(w[k]));
  return V::list(std::move(out));
}
// ------------------------------------------------------ the AST session

struct NodeIndex : clang::RecursiveASTVisitor<NodeIndex> {
  std::map<std::string, const clang::Decl *> decls;
  std::map<std::string, const clang::Stmt *> stmts;
  std::vector<const clang::RecordDecl *> records;
  static std::string id(const void *p) { return "0x" + llvm::utohexstr(reinterpret_cast<uint64_t>(p), true); }
  bool shouldVisitImplicitCode() const { return true; }
  bool VisitDecl(clang::Decl *d) {
    decls[id(d)] = d;
    if (auto *r = llvm::dyn_cast<clang::RecordDecl>(d))
      if (r->isCompleteDefinition()) records.push_back(r);
    return true;
  }
  bool VisitStmt(clang::Stmt *s) {
    stmts[id(s)] = s;
    return true;
  }
};

}  // namespace

struct Session::Impl {
  clang::ASTContext &ctx;
  std::string data;
  Value ast = nullptr;
  NodeIndex index;
  std::map<std::string, std::string> names;  // AST id -> stable name (traces)

  // The unit's macro table: name -> (function-like, replacement token spellings).
  std::map<std::string, std::pair<bool, std::vector<std::string>>> macros;

  Impl(clang::ASTContext &ctx, std::string source, const clang::Preprocessor *pp) : ctx(ctx), data(std::move(source)) {
    if (pp)
      for (const auto &m : pp->macros()) {
        const auto *info = pp->getMacroInfo(m.first);
        if (!info) continue;
        std::vector<std::string> tokens;
        for (const auto &t : info->tokens()) tokens.push_back(pp->getSpelling(t));
        macros[m.first->getName().str()] = {info->isFunctionLike(), std::move(tokens)};
      }
    std::string dump;
    llvm::raw_string_ostream out(dump);
    ctx.getTranslationUnitDecl()->dump(out, /*Deserialize=*/false, clang::ADOF_JSON);
    out.flush();
    auto parsed = llvm::json::parse(dump);
    if (parsed) ast = std::move(*parsed);
    else llvm::consumeError(parsed.takeError());
    index.TraverseDecl(ctx.getTranslationUnitDecl());
    nameNodes(ast);
  }
  void nameNodes(const Value &n) {
    if (const auto *o = n.getAsObject()) {
      const auto id = o->getString("id");
      const auto kind = o->getString("kind");
      if (id && kind && !names.count(id->str())) {
        const Value *pos = o->get("loc");
        if (!pos || !pos->getAsObject() || pos->getAsObject()->empty())
          if (const auto *range = o->getObject("range")) pos = range->get("begin");
        std::string offset;
        if (pos && pos->getAsObject())
          if (auto off = pos->getAsObject()->getInteger("offset")) offset = std::to_string(*off);
        names[id->str()] = kind->str() + ":" + o->getString("name").value_or("").str() + ":" + offset;
      }
      for (const auto &kv : *o)
        if (kv.second.getAsObject() || kv.second.getAsArray()) nameNodes(kv.second);
    } else if (const auto *a = n.getAsArray()) {
      for (const auto &x : *a) nameNodes(x);
    }
  }

  // ------------------------------------------------ layout evidence
  // The values the Python checker obtains from separate probe compilations of
  // the unchanged source, taken from this session's own ASTContext under the
  // same spelling restrictions.

  int64_t intBits() const { return static_cast<int64_t>(ctx.getTypeSize(ctx.IntTy)); }
  int64_t pointerBits() const { return static_cast<int64_t>(ctx.getTypeSize(ctx.VoidPtrTy)); }

  static bool spelledForProbe(const std::string &t) {
    static const std::regex object(R"([A-Za-z_][\w *]*(\[\d+\])*)");
    static const std::regex function(R"([A-Za-z_][\w ]*\**\s*\(\*\)\([\w *,]*\))");
    return std::regex_match(t, object) || std::regex_match(t, function);
  }
  // Whether a probe unit that includes the source could name the type at file
  // scope: every named type in it is declared at file scope; complete; no VLA.
  bool fileScopeNameable(clang::QualType t) const {
    t = t.getCanonicalType().isNull() ? t : t;
    std::function<bool(clang::QualType)> ok = [&](clang::QualType q) -> bool {
      if (q.isNull()) return false;
      if (q->isVariablyModifiedType()) return false;
      if (const auto *td = q->getAs<clang::TypedefType>())
        if (!td->getDecl()->getDeclContext()->getRedeclContext()->isTranslationUnit()) return false;
      if (const auto *p = q->getAs<clang::PointerType>()) return ok(p->getPointeeType());
      if (const auto *a = ctx.getAsArrayType(q)) return ok(a->getElementType());
      if (const auto *f = q->getAs<clang::FunctionProtoType>()) {
        for (auto p : f->getParamTypes())
          if (!ok(p)) return false;
        return ok(f->getReturnType());
      }
      if (const auto *r = q->getAsTagDecl())
        return r->getDeclContext()->getRedeclContext()->isTranslationUnit() &&
               (r->getIdentifier() || r->getTypedefNameForAnonDecl());
      return true;
    };
    return ok(t);
  }
  int64_t probe(clang::QualType t, const std::string &spelled, bool alignment) const {
    if (!spelledForProbe(spelled)) refuse("unsupported sizeof operand");
    if (!fileScopeNameable(t) || t->isIncompleteType() || t->isFunctionType())
      refuse("sizeof operand not established by the configured compiler");
    return alignment ? ctx.getTypeAlignInChars(t).getQuantity() : ctx.getTypeSizeInChars(t).getQuantity();
  }
  const clang::FieldDecl *field(const Value &f) const {
    auto it = index.decls.find(KS(f, "id"));
    if (it == index.decls.end()) structural();
    return llvm::dyn_cast<clang::FieldDecl>(it->second);
  }
  const clang::RecordDecl *recordOf(const Value &r) const {
    auto it = index.decls.find(KS(r, "id"));
    if (it == index.decls.end()) structural();
    const auto *rd = llvm::dyn_cast<clang::RecordDecl>(it->second);
    if (!rd) structural();
    return rd;
  }
  // `__builtin_offsetof(type_name, member[.member])` in bytes.
  int64_t offsetOf(const clang::RecordDecl *record, const std::string &typeName, const std::string &path) const {
    static const std::regex type(R"([A-Za-z_]\w*( [A-Za-z_]\w*)?)");
    static const std::regex member(R"([A-Za-z_]\w*(\.[A-Za-z_]\w*)?)");
    if (!std::regex_match(typeName, type) || !std::regex_match(path, member)) refuse("unsupported offsetof operand");
    int64_t offset = 0;
    const clang::RecordDecl *current = record;
    llvm::StringRef rest = path;
    while (!rest.empty()) {
      auto [name, tail] = rest.split('.');
      const clang::FieldDecl *found = nullptr;
      for (const auto *f : current->fields())
        if (f->getName() == name) found = f;
      if (!found) refuse("sizeof operand not established by the configured compiler");
      offset += static_cast<int64_t>(ctx.getFieldOffset(found) / ctx.getCharWidth());
      rest = tail;
      if (!rest.empty()) {
        current = found->getType()->getAsRecordDecl();
        if (!current || !current->isCompleteDefinition())
          refuse("sizeof operand not established by the configured compiler");
      }
    }
    return offset;
  }

  // record_members.member_type
  static std::optional<std::string> memberType(const Value &f, const std::vector<std::string> &descriptorTypes) {
    const auto &ty = K(f, "type");
    const auto spelled = KS(ty, "qualType");
    const auto plain = GS(ty, "desugaredQualType").value_or(spelled);
    for (const auto &d : descriptorTypes)
      if (spelled == d || plain == d) return std::string("desc");
    static const std::map<std::string, std::string> integers{{"int", "int"},     {"unsigned int", "uint"},
                                                             {"long", "long"},   {"unsigned long", "ulong"},
                                                             {"long long", "llong"}, {"unsigned long long", "ullong"}};
    if (auto it = integers.find(plain); it != integers.end()) return it->second;
    static const std::regex qualified(R"(\*\s*(const|volatile|restrict))");
    if (!plain.empty() && plain.back() == '*' && plain.find('(') == std::string::npos &&
        !std::regex_search(plain, qualified))
      return std::string("ptr");
    return std::nullopt;
  }

  struct Layout {
    V row, members, recordId, fields;
  };
  static V member4(const std::string &k, int64_t bits, int64_t offset, int64_t align) {
    return V{V(k), V(bits), V(offset), V(align)};
  }
  static V rowOf(int64_t size, int64_t align, int64_t pointerBits, const std::vector<V> &members) {
    std::vector<V> row{V("typed_record"), V("0"), V(std::to_string(size)), V(std::to_string(align)),
                       V(std::to_string(pointerBits))};
    for (const auto &m : members)
      row.push_back(V(m[0].s + ":" + std::to_string(m[1].i) + ":" + std::to_string(m[2].i) + ":" +
                      std::to_string(m[3].i)));
    return V::list(std::move(row));
  }

  // record_members.record_layout (tag is "struct X").
  Layout recordLayout(const std::string &tag, const std::vector<std::string> &descriptorTypes) const {
    std::vector<const Value *> found;
    for (const auto &d : inner(ast))
      if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") &&
          "struct " + GS(d, "name").value_or("") == tag && truthyKey(d, "completeDefinition"))
        found.push_back(&d);
    if (found.size() != 1) structural();
    const auto &record = *found[0];
    const auto &fields = innerOr(record);
    bool ok = !fields.empty();
    for (const auto &f : fields)
      ok = ok && is(f, "kind", "FieldDecl") && truthyKey(f, "name") && !truthyKey(f, "isBitfield") && !G(f, "inner") &&
           memberType(f, descriptorTypes);
    if (!ok) refuse("unsupported record representation");
    // tx.record_layouts(source)[tag]: one complete layout of that tag in the unit.
    std::vector<const clang::RecordDecl *> laid;
    for (const auto *r : index.records)
      if (r->isStruct() && "struct " + r->getName().str() == tag && !r->getName().empty()) laid.push_back(r);
    if (laid.size() != 1) structural();
    const auto &layout = ctx.getASTRecordLayout(laid[0]);
    const int64_t size = static_cast<int64_t>(ctx.toBits(layout.getSize()));
    const int64_t align = static_cast<int64_t>(ctx.toBits(layout.getAlignment()));
    std::vector<int64_t> offsets;
    for (unsigned k = 0; k < layout.getFieldCount(); ++k) offsets.push_back(static_cast<int64_t>(layout.getFieldOffset(k)));
    const int64_t intAlign = static_cast<int64_t>(ctx.getTypeAlign(ctx.IntTy));
    bool valid = offsets.size() == fields.size() && size % 8 == 0 && align % 8 == 0 && intAlign % 8 == 0;
    for (auto o : offsets) valid = valid && o % 8 == 0;
    if (!valid) refuse("invalid complete record layout");
    std::vector<std::string> spelled;
    for (const auto &f : fields) spelled.push_back(qual(f));
    for (const auto &s : spelled)
      if (!spelledForProbe(s)) refuse("unsupported sizeof operand");
    std::vector<V> members;
    for (size_t k = 0; k < fields.size(); ++k) {
      const auto *fd = field(fields[k]);
      if (!fd) structural();
      const auto width = probe(fd->getType(), spelled[k], false), fieldAlign = probe(fd->getType(), spelled[k], true);
      members.push_back(member4(*memberType(fields[k], descriptorTypes), width * 8, offsets[k] / 8, fieldAlign));
    }
    for (const auto &m : members) {
      const bool pointer = m[0].s == "ptr" || m[0].s == "desc";
      if (pointer ? m[1].i != pointerBits() : (m[1].i != 16 && m[1].i != 32 && m[1].i != 64))
        refuse("unsupported member width");
    }
    V row;
    const bool allInt = std::all_of(members.begin(), members.end(),
                                    [&](const V &m) { return m[0].s == "int" && m[1].i == intBits(); });
    if (allInt) {
      std::vector<V> r{V("integer_record"), V("0"), V(std::to_string(size / 8)), V(std::to_string(align / 8)),
                       V(std::to_string(intAlign / 8))};
      for (auto o : offsets) r.push_back(V(std::to_string(o / 8)));
      row = V::list(std::move(r));
    } else {
      std::vector<V> r{V("typed_record"), V("0"), V(std::to_string(size / 8)), V(std::to_string(align / 8)),
                       V(std::to_string(pointerBits()))};
      for (const auto &m : members)
        r.push_back(V(m[0].s + ":" + std::to_string(m[1].i) + ":" + std::to_string(m[2].i) + ":" +
                      std::to_string(m[3].i)));
      row = V::list(std::move(r));
    }
    std::vector<V> ids;
    for (const auto &f : fields) ids.push_back(V(KS(f, "id")));
    return {row, V::list(std::move(members)), V(KS(record, "id")), V::list(std::move(ids))};
  }

  // record_members.designator_struct
  std::optional<std::vector<const Value *>> designatorStruct(const std::string &spelling) const {
    if (spelling.rfind("struct ", 0) != 0 || (!spelling.empty() && spelling.back() == '*') ||
        spelling.find('[') != std::string::npos)
      return std::nullopt;
    const auto tag = spelling.substr(7);
    std::vector<const Value *> defs;
    for (const auto &d : inner(ast))
      if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") && GS(d, "name") == tag &&
          truthyKey(d, "completeDefinition"))
        defs.push_back(&d);
    if (defs.size() != 1) return std::nullopt;
    std::vector<const Value *> fields;
    for (const auto &c : innerOr(*defs[0]))
      if (kindOf(c) != "FullComment") fields.push_back(&c);
    static const std::regex fnptr(R"([^()]*\(\*\)\(.*\))");
    if (fields.empty()) return std::nullopt;
    for (const auto *f : fields)
      if (!is(*f, "kind", "FieldDecl") || !truthyKey(*f, "name") || truthyKey(*f, "isBitfield") ||
          !std::regex_match(qual(*f), fnptr))
        return std::nullopt;
    return fields;
  }

  struct Container {
    V row, members, ids, every;
  };
  // record_members.container_layout
  Container containerLayout(const Value &record, const std::string &typeName,
                            const std::vector<std::string> &descriptorTypes, const VSet &ownedIds, bool exported, bool predicate = false) const {
    std::vector<const Value *> fields;
    for (const auto &c : innerOr(record)) {
      if (predicate && is(c,"kind","RecordDecl") && is(c,"tagUsed","struct") && truthyKey(c,"name") &&
          !truthyKey(c,"completeDefinition") && innerOr(c).empty()) continue;
      if (kindOf(c) != "FullComment") fields.push_back(&c);
    }
    bool ok = !fields.empty();
    for (const auto *f : fields) {
      ok = ok && is(*f, "kind", "FieldDecl") && truthyKey(*f, "name") && !truthyKey(*f, "isBitfield");
      for (const auto &c : innerOr(*f)) ok = ok && kindOf(c) == "FullComment";
    }
    if (!ok) refuse("unsupported record representation");
    const auto *rd = recordOf(record);
    std::map<std::string, int64_t> offsets;
    for (const auto *f : fields) offsets[KS(*f, "name")] = offsetOf(rd, typeName, KS(*f, "name"));
    const auto recordType = clang::QualType(ctx.getCanonicalTagType(rd));
    const int64_t size = probe(recordType, typeName, false), align = probe(recordType, typeName, true);
    std::vector<V> every;
    for (const auto *f : fields)
      every.push_back(V{V(KS(*f, "id")), V(KS(*f, "name")), V(offsets[KS(*f, "name")]),
                        V(GS(K(*f, "type"), "desugaredQualType").value_or(qual(*f)))});
    auto plainOf = [](const Value &f) { return GS(K(f, "type"), "desugaredQualType").value_or(qual(f)); };
    auto unmodeled = [&](const Value &f) {
      const auto plain = plainOf(f);
      // record_members.unmodeled: P5 nested records and arrays; C9 enums and function pointers.
      static const std::regex functionPointer("\\(\\*(const|volatile| )*\\)\\(");
      return ((plain.rfind("struct ", 0) == 0 || plain.rfind("union ", 0) == 0 || plain.rfind("enum ", 0) == 0) &&
              plain.back() != '*') ||
             plain.find('[') != std::string::npos || std::regex_search(plain, functionPointer);
    };
    std::map<std::string, std::vector<const Value *>> flat;
    if (exported)
      for (const auto *f : fields)
        if (auto in = designatorStruct(plainOf(*f))) flat[KS(*f, "id")] = *in;
    if (!flat.empty()) {
      struct Item {
        V key;
        std::optional<V> member;  // complete member for a designator; none for a plain field
      };
      std::vector<Item> result;
      for (const auto *f : fields) {
        const auto id = KS(*f, "id");
        if (auto it = flat.find(id); it != flat.end()) {
          for (const auto *g : it->second) {
            const auto path = KS(*f, "name") + "." + KS(*g, "name");
            const auto where = offsetOf(rd, typeName, path);
            const auto t = field(*g)->getType();
            const auto spelled = qual(*g);
            result.push_back({V{V(id), V(KS(*g, "id"))},
                              member4("fn", probe(t, spelled, false) * 8, where, probe(t, spelled, true))});
          }
        } else if (!unmodeled(*f)) {
          result.push_back({V(id), std::nullopt});
        } else {
          refuse("unsupported nested member of an exported record");
        }
      }
      std::vector<V> members, ids;
      for (auto &item : result) {
        if (!item.member) {
          const Value *f = nullptr;
          for (const auto *x : fields)
            if (KS(*x, "id") == item.key.s) f = x;
          auto kind = memberType(*f, descriptorTypes);
          if (!kind) refuse("unsupported record representation");
          if (ownedIds.contains(V(KS(*f, "id")))) {
            if (*kind != "ptr") refuse("owned member is not a data pointer");
            kind = "own";
          }
          const auto t = field(*f)->getType();
          item.member = member4(*kind, probe(t, qual(*f), false) * 8, offsets[KS(*f, "name")], probe(t, qual(*f), true));
        }
        members.push_back(*item.member);
        ids.push_back(item.key);
      }
      for (const auto &m : members) {
        const bool pointer = m[0].s == "ptr" || m[0].s == "desc" || m[0].s == "own" || m[0].s == "fn";
        if (pointer ? m[1].i != pointerBits() : (m[1].i != 16 && m[1].i != 32 && m[1].i != 64))
          refuse("unsupported member width");
      }
      return {rowOf(size, align, pointerBits(), members), V::list(members), V::list(ids), V::list(every)};
    }
    std::vector<const Value *> modeled;
    for (const auto *f : fields)
      if (!unmodeled(*f)) modeled.push_back(f);
    for (const auto *f : modeled)
      if (!memberType(*f, descriptorTypes)) refuse("unsupported record representation");
    std::vector<V> members, ids;
    for (const auto *f : modeled) {
      auto kind = *memberType(*f, descriptorTypes);
      if (ownedIds.contains(V(KS(*f, "id")))) {
        if (kind != "ptr") refuse("owned member is not a data pointer");
        kind = "own";
      }
      const auto t = field(*f)->getType();
      members.push_back(member4(kind, probe(t, qual(*f), false) * 8, offsets[KS(*f, "name")], probe(t, qual(*f), true)));
      ids.push_back(V(KS(*f, "id")));
    }
    for (const auto &m : members) {
      const bool pointer = m[0].s == "ptr" || m[0].s == "desc" || m[0].s == "own";
      if (pointer ? m[1].i != pointerBits() : (m[1].i != 16 && m[1].i != 32 && m[1].i != 64))
        refuse("unsupported member width");
    }
    return {rowOf(size, align, pointerBits(), members), V::list(members), V::list(ids), V::list(every)};
  }

  // The size of a container named by typedef or tag.
  int64_t containerSize(const Value &record, const std::string &typeName) const {
    return probe(clang::QualType(ctx.getCanonicalTagType(recordOf(record))), typeName, false);
  }
  // `sizeof(T)` of a UnaryExprOrTypeTraitExpr node.
  int64_t sizeofNode(const Value &n) const {
    auto it = index.stmts.find(KS(n, "id"));
    if (it == index.stmts.end()) structural();
    const auto *e = llvm::dyn_cast<clang::UnaryExprOrTypeTraitExpr>(it->second);
    if (!e || !e->isArgumentType()) structural();
    return probe(e->getArgumentType(), KS(K(n, "argType"), "qualType"), false);
  }

  Outcome check(const std::string &name, const std::string &graph, const Array &declarations,
                const std::string &filesSha, Object *trace, const Array *binding);
  // The correspondence's own evaluation of an object-like macro chain to one integer literal.
  std::optional<int64_t> macroConstant(const std::string &name, int depth = 0) const {
    const auto it = macros.find(name);
    if (depth > 16 || it == macros.end() || it->second.first) return std::nullopt;
    auto tokens = it->second.second;
    while (tokens.size() >= 2 && tokens.front() == "(" && tokens.back() == ")") {
      int level = 0;
      bool ok = true;
      for (size_t k = 1; k + 1 < tokens.size(); ++k) {
        level += tokens[k] == "(";
        level -= tokens[k] == ")";
        ok = ok && level >= 0;
      }
      if (!ok || level) break;
      tokens = std::vector<std::string>(tokens.begin() + 1, tokens.end() - 1);
    }
    if (tokens.size() != 1) return std::nullopt;
    static const std::regex identifier("[A-Za-z_][A-Za-z0-9_]*");
    if (std::regex_match(tokens[0], identifier)) return macroConstant(tokens[0], depth + 1);
    static const std::regex literal("(0[xX][0-9a-fA-F]+|0[0-7]*|[1-9][0-9]*)([uU]?[lL]{0,2}|[lL]{1,2}[uU])");
    std::smatch m;
    if (!std::regex_match(tokens[0], m, literal)) return std::nullopt;
    const std::string digits = m[1];
    if (digits.size() > 18) return std::nullopt;
    const bool hexadecimal = digits.size() > 1 && (digits[1] == 'x' || digits[1] == 'X');
    return static_cast<int64_t>(std::stoll(hexadecimal ? digits.substr(2) : digits, nullptr,
                                           hexadecimal ? 16 : digits.size() > 1 && digits[0] == '0' ? 8 : 10));
  }
  // The snapshot digest of an included file of this unit, by its name as included.
  std::optional<std::string> includedDigest(const std::string &path) const {
    const auto &sm = ctx.getSourceManager();
    for (auto it = sm.fileinfo_begin(); it != sm.fileinfo_end(); ++it) {
      if (it->first.getName() != path) continue;
      if (const auto buffer = it->second->getBufferIfLoaded()) return sha(buffer->getBuffer());
    }
    return std::nullopt;
  }
  Outcome composition(const Object &pRow, const std::string &pGraph, const Object &cRow, const std::string &cGraph,
                      const Array &contracts, bool closure = false);
};

// ------------------------------------------------------------------ check

Outcome Session::Impl::check(const std::string &name, const std::string &graph, const Array &declarations,
                             const std::string &filesSha, Object *trace, const Array *binding) {
  Array needs, pathsTrace;
  std::vector<std::pair<V, V>> bindingTrace;
  std::string context = "setup";
  auto need = [&](bool test, const std::string &message) {
    if (trace) needs.push_back(Array{message, test, context});
    if (!test) refuse(message);
  };
  Outcome outcome;
  V resultV;
  Value resultJson = nullptr;
  try {
    if (ast.kind() == Value::Null) structural();
    need(sha(data) == filesSha, "source changed during allocator correspondence");
    // A derived alignment's binding, checked against this unit independently of the binding
    // step: the configuration header is the unit's, the constant evaluates (from this parse's
    // own macro table) to the bound value, and the acquisition declares that value.
    if (binding)
      for (const auto &b : *binding) {
        const auto &header = K(b, "configuration_header");
        const auto digest = includedDigest(KS(header, "path"));
        need(digest && *digest == KS(header, "sha256"), "alignment binding configuration header is not the analysed unit's");
        const auto value = O(b).getInteger("value");
        const auto constant = macroConstant(KS(b, "constant"));
        need(value && constant && *constant == *value, "alignment binding constant differs from the analysed unit's");
        std::vector<const Value *> acquires;
        for (const auto &r : declarations)
          if (GS(r, "function") == KS(b, "function") && is(r, "effect", "allocator_acquire")) acquires.push_back(&r);
        const auto *param = acquires.size() == 1 ? G(*acquires[0], "parameter") : nullptr;
        const auto *alignment = param ? G(*param, "alignment") : nullptr;
        need(alignment && alignment->getAsInteger() && *alignment->getAsInteger() == *value,
             "declared acquisition alignment differs from its binding");
      }
    // decls = {d["id"]: d for d in ast["inner"] if "id" in d}
    std::map<std::string, const Value *> decls;
    for (const auto &d : inner(ast))
      if (auto id = GS(d, "id"); id && !decls.count(*id)) decls[*id] = &d;
    for (const auto &d : inner(ast))
      if (auto id = GS(d, "id")) decls[*id] = &d;
    std::vector<std::pair<std::string, int64_t>> confirmed;

    auto line = [&](const Value &n) -> int64_t {
      const auto &pos = K(K(n, "range"), "begin");
      need(G(pos, "offset") && !G(pos, "spellingLoc") && !G(pos, "expansionLoc"), "unsupported macro evaluation site");
      const auto offset = O(pos).getInteger("offset");
      if (!offset || *offset < 0) structural();
      const size_t end = std::min(static_cast<size_t>(*offset), data.size());
      return static_cast<int64_t>(std::count(data.begin(), data.begin() + static_cast<long>(end), '\n')) + 1;
    };
    auto ref = [&](const Value &start) -> std::string {
      const auto &n = strip(start, {"LValueToRValue", "FunctionToPointerDecay"});
      need(kindOf(n) == "DeclRefExpr", "expected direct binding");
      return KS(K(n, "referencedDecl"), "id");
    };

    // ---- declared interface ----
    std::map<std::string, const Value *> rows;
    for (const auto &d : declarations) rows[KS(d, "function")] = &d;
    std::vector<const Value *> acquires, releases;
    for (const auto &r : declarations) {
      if (is(r, "effect", "allocator_acquire")) acquires.push_back(&r);
      if (is(r, "effect", "allocator_release")) releases.push_back(&r);
    }
    if (acquires.size() != 1 || releases.size() != 1) structural();
    const auto &acquire = *acquires[0];
    const auto &release = *releases[0];
    if (!rows.count(name)) structural();
    const auto &caller = *rows[name];
    const bool borrowing = is(caller, "effect", "borrowed_record");  // the receiver is lent: the caller keeps ownership
    const bool provider = is(caller, "effect", "consumed_record") || borrowing;
    const bool factory = is(caller, "effect", "exported_record");
    {
      const auto *param = G(caller, "parameter");
      need(provider || factory ||
               (is(caller, "effect", "scalar_function") && param && param->getAsArray() && !param->getAsArray()->empty()),
           "expected a closed descriptor caller or consumed-record provider");
    }
    need(is(caller, "evidence", "definition"), "expected a checked definition");
    const bool copyPreserves = KS(K(acquire, "parameter"), "copy") == "same_instance";

    auto interface = [&](const Value &row, const std::string &result, size_t arity) {
      std::vector<const Value *> named;
      for (const auto &kv : decls)
        if (is(*kv.second, "kind", "FunctionDecl") && GS(*kv.second, "name") == KS(row, "function"))
          named.push_back(kv.second);
      // Python iterates decls.values() in AST order.
      std::vector<const Value *> ordered;
      for (const auto &d : inner(ast))
        if (std::find(named.begin(), named.end(), &d) != named.end()) ordered.push_back(&d);
      bool noBody = !ordered.empty();
      for (const auto *d : ordered)
        for (const auto &c : innerOr(*d))
          if (kindOf(c) == "CompoundStmt") noBody = false;
      need(noBody, "assumed allocator primitive has a definition in this translation unit");
      std::set<std::vector<std::string>> types;
      for (const auto *d : ordered) {
        std::vector<const Value *> params, others;
        for (const auto &c : innerOr(*d)) {
          if (kindOf(c) == "ParmVarDecl") params.push_back(&c);
          else if (kindOf(c) != "FullComment") others.push_back(&c);
        }
        const auto storage = GS(*d, "storageClass");
        need(params.size() == arity && others.empty() && storage != "static" && storage != "extern" &&
                 !truthyKey(*d, "variadic") && llvm::StringRef(qual(*d)).starts_with(result + "("),
             "allocator primitive declaration mismatch");
        std::vector<std::string> t;
        for (const auto *p : params) t.push_back(qual(*p));
        types.insert(t);
      }
      need(types.size() == 1, "inconsistent allocator primitive redeclarations");
      std::set<std::string> ids;
      for (const auto *d : ordered) ids.insert(KS(*d, "id"));
      return std::make_pair(ids, *types.begin());
    };
    const auto acquired = interface(acquire, "void *", 2);
    const auto releasedIface = interface(release, "void ", 3);
    const std::set<std::string> &acqIds = acquired.first, &relIds = releasedIface.first;
    const std::vector<std::string> &acqTypes = acquired.second, &relTypes = releasedIface.second;
    const auto &a = K(acquire, "parameter");
    const auto &r = K(release, "parameter");
    auto at = [](const std::vector<std::string> &v, const Value &k) -> std::string {
      auto i = k.getAsInteger();
      if (!i) structural();
      int64_t idx = *i < 0 ? static_cast<int64_t>(v.size()) + *i : *i;
      if (idx < 0 || idx >= static_cast<int64_t>(v.size())) structural();
      return v[static_cast<size_t>(idx)];
    };
    const auto descriptorPointer = at(acqTypes, K(a, "descriptor"));
    need(llvm::StringRef(descriptorPointer).ends_with(" *") && at(relTypes, K(r, "descriptor")) == descriptorPointer &&
             at(acqTypes, K(a, "size")) == "size_t" && at(relTypes, K(r, "size")) == "size_t" &&
             at(relTypes, K(r, "base")) == "void *",
         "allocator interface formals differ from contract");
    const auto descriptorType = descriptorPointer.substr(0, descriptorPointer.size() - 2);
    // M3: a declared resize (`allocator_resize`): `void *f(D *, void *, size_t old, size_t new)`.
    std::vector<const Value *> resizes;
    for (const auto &x : declarations)
      if (is(x, "effect", "allocator_resize")) resizes.push_back(&x);
    std::set<std::string> resIds;
    const Value *zParam = nullptr;
    if (!resizes.empty()) {
      need(resizes.size() == 1, "more than one declared resize");
      const auto resized = interface(*resizes[0], "void *", 4);
      zParam = &K(*resizes[0], "parameter");
      need(at(resized.second, K(*zParam, "descriptor")) == descriptorPointer &&
               at(resized.second, K(*zParam, "base")) == "void *" &&
               at(resized.second, K(*zParam, "old_size")) == "size_t" &&
               at(resized.second, K(*zParam, "new_size")) == "size_t",
           "resize interface formals differ from contract");
      resIds = resized.first;
      // M4 (R5): an optional "preserves": "prefix" declares the published content preservation.
      std::set<std::string> zKeys;
      for (const auto &kv : O(*zParam)) zKeys.insert(kv.first.str());
      zKeys.erase("preserves");
      need(zKeys == std::set<std::string>{"descriptor", "base", "old_size", "new_size"} &&
               (!O(*zParam).get("preserves") || is(*zParam, "preserves", "prefix")),
           "resize interface formals differ from contract");
    }
    // Whether n calls the declared resize (no obligation is evaluated: existing traces are unchanged).
    auto resizeTarget = [&](const Value &n) -> bool {
      if (resIds.empty() || !is(n, "kind", "CallExpr") || innerOr(n).empty()) return false;
      const Value *callee = &innerOr(n)[0];
      while (is(*callee, "kind", "ParenExpr") || is(*callee, "castKind", "FunctionToPointerDecay")) {
        if (innerOr(*callee).empty()) return false;
        callee = &innerOr(*callee)[0];
      }
      if (!is(*callee, "kind", "DeclRefExpr")) return false;
      const auto id = GS(K(*callee, "referencedDecl"), "id");
      return id && resIds.count(*id);
    };
    // M3's restricted failure branch: `if (!x) return ...;` with no else.
    auto failureShape = [&](const Value &n, const V &var) -> bool {
      if (!is(n, "kind", "IfStmt") || innerOr(n).size() != 2) return false;
      const auto &test = innerOr(n)[0];
      const Value *then = &innerOr(n)[1];
      if (!is(test, "kind", "UnaryOperator") || !is(test, "opcode", "!") || innerOr(test).empty()) return false;
      const Value *x = &innerOr(test)[0];
      while (is(*x, "kind", "ParenExpr") || is(*x, "castKind", "LValueToRValue") || is(*x, "castKind", "PointerToBoolean") ||
             is(*x, "castKind", "NoOp")) {
        if (innerOr(*x).empty()) return false;
        x = &innerOr(*x)[0];
      }
      if (!is(*x, "kind", "DeclRefExpr") || GS(K(*x, "referencedDecl"), "id") != std::optional<std::string>(var.s))
        return false;
      if (is(*then, "kind", "CompoundStmt") && innerOr(*then).size() == 1) then = &innerOr(*then)[0];
      return is(*then, "kind", "ReturnStmt");
    };

    // ---- caller declaration ----
    std::vector<const Value *> fns;
    for (const auto &f : inner(ast))
      if (is(f, "kind", "FunctionDecl") && GS(f, "name") == name) {
        bool body = false;
        for (const auto &c : innerOr(f)) body = body || kindOf(c) == "CompoundStmt";
        if (body) fns.push_back(&f);
      }
    if (fns.size() != 1) structural();
    const auto &fn = *fns[0];
    std::vector<const Value *> params;
    std::vector<const Value *> bodies;
    for (const auto &c : inner(fn)) {
      if (kindOf(c) == "ParmVarDecl") params.push_back(&c);
      if (kindOf(c) == "CompoundStmt") bodies.push_back(&c);
    }
    if (bodies.size() != 1) structural();
    const Value *bodyNode = bodies[0];
    llvm::json::Value conditionView(nullptr);  // S1-C: the specialized body, when an entry condition decides a test
    const auto &begin = K(K(fn, "range"), "begin");
    const auto &end = K(K(fn, "range"), "end");
    {
      bool ok = true;
      for (const Value *pos : {&begin, &end, &K(fn, "loc")})
        for (const char *k : {"includedFrom", "spellingLoc", "expansionLoc"}) ok = ok && !G(*pos, k);
      ok = ok && G(begin, "offset") && G(end, "offset");
      if (ok) {
        const auto off = O(K(fn, "loc")).getInteger("offset");
        if (!off) structural();
        ok = llvm::StringRef(data).substr(static_cast<size_t>(*off)).starts_with(name);
      }
      need(ok, "caller definition is not located in the analysed source file");
    }
    {
      const auto b = static_cast<size_t>(*O(begin).getInteger("offset"));
      const auto e = static_cast<size_t>(*O(end).getInteger("offset"));
      static const std::regex directive(R"((^|\n)[ \t]*#)");
      const std::string text = data.substr(std::min(b, data.size()), e > b ? e - b : 0);
      need(!std::regex_search(text, directive), "preprocessor directive inside the caller definition");
    }
    // S1-C (allocator_correspondence): an entry condition decides the source's test of the condition value. The
    // body's first statement declares that value, initialized by the condition's accessor applied to formal 0; the
    // next is an `if` testing exactly that value (`!v` or `v`). The analysed body is the specialized one: the
    // declaration (only when it names a path value), the selected branch, and the statements after the `if` unless
    // the selected branch ends in a return. The excluded branch is never analysed.
    const Value *conditionSpec = provider ? G(K(caller, "parameter"), "condition") : nullptr;
    const Value *conditionVar = nullptr;
    if (conditionSpec) {
      auto bare = [&](const Value *n, std::initializer_list<const char *> casts) {
        while (n) {
          bool strip = is(*n, "kind", "ParenExpr");
          for (const char *c : casts) strip = strip || (is(*n, "kind", "ImplicitCastExpr") && is(*n, "castKind", c));
          if (!strip || innerOr(*n).empty()) break;
          n = &innerOr(*n)[0];
        }
        return n;
      };
      auto loadOf = [&](const Value *n, const std::optional<std::string> &declId) {
        n = bare(n, {});
        n = n && is(*n, "kind", "ImplicitCastExpr") && is(*n, "castKind", "LValueToRValue") && !innerOr(*n).empty()
                ? bare(&innerOr(*n)[0], {}) : nullptr;
        return n && is(*n, "kind", "DeclRefExpr") && G(*n, "referencedDecl") && declId &&
               GS(K(*n, "referencedDecl"), "id") == declId;
      };
      const bool nullCondition = O(*conditionSpec).getBoolean("null").value_or(false);
      const auto &stmts = innerOr(*bodyNode);
      const Value *d0 = !stmts.empty() ? &stmts[0] : nullptr;
      const Value *v = d0 && is(*d0, "kind", "DeclStmt") && innerOr(*d0).size() == 1 ? &innerOr(*d0)[0] : nullptr;
      const Value *init = v && is(*v, "kind", "VarDecl") && is(*v, "init", "c") && !G(*v, "storageClass") &&
                                  innerOr(*v).size() == 1 ? bare(&innerOr(*v)[0], {}) : nullptr;
      const Value *callee = init && is(*init, "kind", "CallExpr") && innerOr(*init).size() == 2
                                ? bare(&innerOr(*init)[0], {"FunctionToPointerDecay"}) : nullptr;
      const Value *arg = callee ? bare(&innerOr(*init)[1], {}) : nullptr;
      if (arg && is(*arg, "kind", "ImplicitCastExpr") && is(*arg, "castKind", "NoOp") && !innerOr(*arg).empty())
        arg = &innerOr(*arg)[0];
      need(callee && is(*callee, "kind", "DeclRefExpr") && G(*callee, "referencedDecl") &&
               is(K(*callee, "referencedDecl"), "kind", "FunctionDecl") &&
               GS(K(*callee, "referencedDecl"), "name") == GS(*conditionSpec, "accessor") && !params.empty() &&
               loadOf(arg, GS(*params[0], "id")),
           "the condition value is not the condition accessor's read of formal 0, declared first");
      const Value *t = stmts.size() > 1 ? &stmts[1] : nullptr;
      const Value *test = t && is(*t, "kind", "IfStmt") && !truthyKey(*t, "hasInit") && !truthyKey(*t, "hasVar") &&
                                  (innerOr(*t).size() == 2 || innerOr(*t).size() == 3) ? bare(&innerOr(*t)[0], {}) : nullptr;
      const bool negated = test && is(*test, "kind", "UnaryOperator") && is(*test, "opcode", "!") && !innerOr(*test).empty();
      const Value *tested = test ? bare(negated ? bare(&innerOr(*test)[0], {}) : test, {"PointerToBoolean"}) : nullptr;
      need(t && test && loadOf(tested, GS(*v, "id")), "the condition value is not tested by the next statement");
      const bool holds = negated == nullCondition;  // the test's outcome under the condition
      const Value *branch = holds ? &innerOr(*t)[1] : (innerOr(*t).size() == 3 ? &innerOr(*t)[2] : nullptr);
      const bool ends = branch && (is(*branch, "kind", "ReturnStmt") ||
                                   (is(*branch, "kind", "CompoundStmt") && !innerOr(*branch).empty() &&
                                    is(innerOr(*branch).back(), "kind", "ReturnStmt")));
      llvm::json::Array view;
      if (!nullCondition) view.push_back(*d0);
      if (branch) view.push_back(*branch);
      if (!ends)
        for (size_t i = 2; i < stmts.size(); ++i) view.push_back(stmts[i]);
      llvm::json::Object o = *bodyNode->getAsObject();
      o["inner"] = std::move(view);
      conditionView = std::move(o);
      bodyNode = &conditionView;
      std::function<int64_t(const Value &)> mentions = [&](const Value &n) -> int64_t {
        int64_t here = is(n, "kind", "DeclRefExpr") && G(n, "referencedDecl") &&
                       GS(K(n, "referencedDecl"), "id") == GS(*v, "id");
        for (const auto &c : innerOr(n)) here += mentions(c);
        return here;
      };
      // A null condition value is never used beyond its test: never dereferenced, passed, copied or reassigned.
      need(!nullCondition || mentions(*bodyNode) == 0, "the condition value is used other than by its test");
      conditionVar = v;
    }
    const auto &body = *bodyNode;

    // entry: the provider's or factory's resolved contract.
    struct Entry {
      const Value *spec = nullptr;
      std::string typeName;
      V row, members, modeled;
      int64_t descriptor = 0, owned = 0, extent = 0, size = 0;
      std::string receiver, first;
      bool unnamed = false;  // a borrowed receiver the body never downcasts
      bool direct = false;   // DC1/DC2: the receiver formal is the record itself
      bool constReceiver = false;
      bool scalar = false;   // an int-result provider (M2a)
      std::set<std::string> inputs;  // declared provider formals (M2a), by declaration id
      std::map<std::string, std::string> inputKind;  // declaration id -> size | byte_source
      std::map<int64_t, std::string> sizeInputs;     // M2c: ordinal -> declaration id of each `size` formal
      std::map<std::string, int64_t> regionSources;  // M5: byte sources with a declared region: id -> ordinal
      std::vector<std::vector<std::string>> sourceRows;  // M5: their declared premises, as graph rows
      bool arith = false;                            // M2c: path arithmetic is available
      // L3c: the premised interface: the table's extent, and each slot by member declaration id:
      // (name, configured offset, provider id).
      bool hasInterface = false;
      // L3d: the access path's steps (member declaration id, target spelling, explicit designation), its
      // nullable root, and the path locals by declaration id (their level).
      std::vector<std::tuple<std::string, std::string, bool, std::vector<std::string>>> path;  // E2: + `within` ids
      bool pathNullable = false;
      bool conjunction = false;
      std::vector<std::pair<std::string,const Value *>> predicate;
      // E2: declared member writes (level, embedded member ids, member id), value formals, reported footprints.
      std::vector<std::tuple<int64_t, std::vector<std::string>, std::string>> memberWrites;
      std::set<std::string> valueFormals;
      llvm::json::Array footprints;
      // S2: declared reads (level, embedded member ids, member id) and imported calls (name -> argument level).
      std::vector<std::tuple<int64_t, std::vector<std::string>, std::string>> memberReads;
      std::map<std::string, int64_t> imported;
      std::map<std::string, int64_t> pathLocals;
      std::map<std::string, int64_t> accessors;  // S1-B: a bound accessor's name -> the step (level) it reads
      int64_t table = 0;
      std::map<std::string, std::tuple<std::string, int64_t, int64_t>> slots;
      std::vector<int64_t> scalarMembers;  // symbolic scalar entry members (M2b), by ordinal
      std::vector<std::vector<std::string>> relationRows;  // their declared relations, as graph rows
      std::vector<std::vector<std::string>> exitRows;      // M4: declared exit relations, as graph rows
      std::vector<std::vector<std::string>> initializedRows;  // M4: the initialized-prefix member
      std::optional<std::string> input;
      VSet discarded;
      std::vector<std::pair<std::string, std::string>> queries;  // id -> function (insertion order)
      bool hasQuery(const std::string &id) const {
        for (const auto &q : queries)
          if (q.first == id) return true;
        return false;
      }
    } entry;
    std::function<const std::tuple<std::string, int64_t, int64_t> *(const Value &)> dispatchCall =
        [](const Value &) -> const std::tuple<std::string, int64_t, int64_t> * { return nullptr; };
    std::function<std::optional<int64_t>(const Value &)> pathLevel =
        [](const Value &) -> std::optional<int64_t> { return std::nullopt; };
    // M1 (allocator_correspondence.direct_call): a direct call of a declared callee; its target id.
    std::set<int64_t> nullableCallIds;  // M1.2 (allocator_correspondence): pins declaring a nullable-entry callee
    std::function<std::optional<int64_t>(const Value &)> directCall =
        [](const Value &) -> std::optional<int64_t> { return std::nullopt; };
    // E2: member chains through embedded members, the step a member read takes, and declared member writes.
    std::function<const Value *(const Value &, const std::vector<std::string> &, const std::string &)> chainBase;
    std::function<std::optional<int64_t>(const Value &)> stepLevel =
        [](const Value &) -> std::optional<int64_t> { return std::nullopt; };
    std::function<bool(const Value &)> declaredWrite = [](const Value &) { return false; };
    // S2: unmodelled conditions over declared reads and imported calls (allocator_correspondence.unmodelled).
    std::function<bool(const Value &)> unmodelled = [](const Value &) { return false; };
    std::function<int64_t(const Value &)> unmodelledUses = [](const Value &) -> int64_t { return 0; };
    // E2: a write's value: an integer literal (possibly negated) or a value formal.
    auto writeValue = [](const Value &v0) -> const Value & {
      // through its integer conversions (allocator_correspondence.WRITE_CASTS)
      const Value *v = &strip(v0, {"LValueToRValue", "IntegralCast", "IntegralToBoolean"});
      if (kindOf(*v) == "UnaryOperator" && KS(*v, "opcode") == "-")
        v = &strip(child(*v), {"LValueToRValue", "IntegralCast", "IntegralToBoolean"});
      return *v;
    };
    std::vector<std::string> formals;
    auto specKeys = [&](const Value &spec) {
      std::set<std::string> keys;
      for (const auto &kv : O(spec)) keys.insert(kv.first.str());
      return keys;
    };
    auto resolveContainer = [&](const Value &spec, const char *what) -> std::pair<const Value *, std::string> {
      std::vector<const Value *> named, tagged;
      for (const auto &d : inner(ast)) {
        if (is(d, "kind", "TypedefDecl") && GS(d, "name") == KS(spec, "container")) named.push_back(&d);
        if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") && GS(d, "name") == KS(spec, "container") &&
            truthyKey(d, "completeDefinition"))
          tagged.push_back(&d);
      }
      if (G(spec,"predicate") && named.size() == 1 && tagged.size() == 1) {
        const auto td = index.decls.find(KS(*named.front(),"id"));
        const auto *alias = td == index.decls.end() ? nullptr : llvm::dyn_cast<clang::TypedefDecl>(td->second);
        if (alias && alias->getUnderlyingType()->getAsRecordDecl() == recordOf(*tagged.front()))
          tagged.clear();
      }
      need(named.size() + tagged.size() == 1, std::string(what) + " container is not uniquely declared");
      std::string recordId, typeName;
      if (!named.empty()) {
        std::vector<const Value *> targets;
        for (const auto &c : innerOr(*named[0]))
          if (kindOf(c) == "RecordType") targets.push_back(&c);
        if (targets.size() != 1) structural();
        recordId = KS(K(*targets[0], "decl"), "id");
        typeName = KS(spec, "container");
      } else {
        recordId = KS(*tagged[0], "id");
        typeName = "struct " + KS(spec, "container");
      }
      std::vector<const Value *> records;
      for (const auto &d : inner(ast))
        if (is(d, "kind", "RecordDecl") && GS(d, "id") == recordId && truthyKey(d, "completeDefinition") &&
            is(d, "tagUsed", "struct"))
          records.push_back(&d);
      if (records.size() != 1) structural();
      return {records[0], typeName};
    };
    auto fieldsByName = [&](const Value &record) {
      std::map<std::string, const Value *> byName;
      for (const auto &f : innerOr(record))
        if (is(f, "kind", "FieldDecl")) byName[KS(f, "name")] = &f;
      return byName;
    };
    auto countUses = [&](const Value &n, const std::string &decl) {
      std::function<int64_t(const Value &)> uses = [&](const Value &x) -> int64_t {
        int64_t here = is(x, "kind", "DeclRefExpr") && G(x, "referencedDecl") && GS(K(x, "referencedDecl"), "id") == decl;
        for (const auto &c : innerOr(x)) here += uses(c);
        return here;
      };
      return uses(n);
    };
    auto modeledIndex = [](const V &modeled, const V &id) -> std::optional<int64_t> {
      for (size_t k = 0; k < modeled.l.size(); ++k)
        if (modeled.l[k] == id) return static_cast<int64_t>(k);
      return std::nullopt;
    };
    if (provider) {
      const auto &spec = K(caller, "parameter");
      // DC1/DC2 (allocator_correspondence): a direct record, borrowed only, within the formally covered subset.
      const bool direct = is(spec, "designation", "direct");
      {
        bool outside = false;
        for (const char *k : {"interface", "path", "accesses", "values", "imports", "calls", "condition"})
          outside = outside || G(spec, k) != nullptr;
        need(!G(spec, "designation") || (direct && borrowing && !G(spec, "first_member") && !outside),
             "unsupported direct-record contract");
      }
      entry.direct = direct;
      auto wantedKeys = std::set<std::string>{"receiver", "container", "alignment", "descriptor",
                                              "owned", "nullable", "extent"};
      if (!direct) wantedKeys.insert("first_member");
      if (borrowing) wantedKeys.insert("mode");
      auto presentKeys = specKeys(spec);
      presentKeys.erase("inputs");
      presentKeys.erase("result");
      presentKeys.erase("scalars");
      presentKeys.erase("relations");
      presentKeys.erase("exit_relations");
      presentKeys.erase("initialized");
      presentKeys.erase("interface");
      presentKeys.erase("path");
      presentKeys.erase("accesses");  // E2
      presentKeys.erase("values");
      presentKeys.erase("imports");  // S2
      presentKeys.erase("calls");  // M1
      presentKeys.erase("condition");  // S1-C
      presentKeys.erase("predicate");
      presentKeys.erase("designation");  // DC1/DC2
      const auto *inputList = O(spec).getArray("inputs");
      const auto *valueList = O(spec).getArray("values");
      const bool scalarResult = is(spec, "result", "scalar");
      need(presentKeys == wantedKeys && O(spec).getInteger("receiver") == 0 &&
               (!borrowing || is(spec, "mode", "shared") || is(spec, "mode", "exclusive")) &&
               params.size() == 1 + (inputList ? inputList->size() : 0) + (valueList ? valueList->size() : 0) &&
               llvm::StringRef(qual(fn)).starts_with(scalarResult ? "int (" : "void ("),
           "provider declaration differs from its consumed-record contract");
      // Provider signature (M2a): each further formal has its declared kind, in order.
      if (inputList && !inputList->empty()) {
        static const std::set<std::string> byteSource{"const char *", "const unsigned char *", "const signed char *",
                                                      "const void *"};
        bool typed = true;
        for (const auto &x : *inputList) {
          const auto ordinal = static_cast<size_t>(*K(x, "parameter").getAsInteger());
          const auto type = qual(*params[ordinal]);
          typed = typed && (is(x, "kind", "size") ? type == "size_t" : byteSource.count(type) != 0);
          entry.inputs.insert(KS(*params[ordinal], "id"));
          entry.inputKind[KS(*params[ordinal], "id")] = KS(x, "kind");
          if (is(x, "kind", "size")) entry.sizeInputs[static_cast<int64_t>(ordinal)] = KS(*params[ordinal], "id");
          if (G(x, "region")) entry.regionSources[KS(*params[ordinal], "id")] = static_cast<int64_t>(ordinal);
        }
        need(typed, "provider formal type differs from its contract");
        // M5: the byte-source premises, exactly as declared (regions, then disjointness, then exclusivity).
        for (const auto &x : *inputList)
          if (G(x, "region"))
            entry.sourceRows.push_back({"source_region", std::to_string(*K(x, "parameter").getAsInteger()),
                                        std::to_string(*K(K(x, "region"), "length").getAsInteger())});
        for (const char *flag : {"disjoint", "unshared"})
          for (const auto &x : *inputList)
            if (G(x, flag)) entry.sourceRows.push_back({std::string("source_") + flag,
                                                         std::to_string(*K(x, "parameter").getAsInteger())});
      }
      // E2: value formals, after the inputs, each an `int` used only as a declared member write's value.
      if (valueList)
        for (const auto &v : *valueList) {
          const auto ordinal = v.getAsInteger();
          need(ordinal && *ordinal > static_cast<int64_t>(inputList ? inputList->size() : 0) &&
                   *ordinal < static_cast<int64_t>(params.size()) && qual(*params[static_cast<size_t>(*ordinal)]) == "int",
               "provider formal type differs from its contract");
          entry.valueFormals.insert(KS(*params[static_cast<size_t>(*ordinal)], "id"));
        }
      entry.scalar = scalarResult;
      auto [record, typeName] = resolveContainer(spec, "consumed");
      auto byName = fieldsByName(*record);
      need((direct || byName.count(KS(spec, "first_member"))) && byName.count(KS(spec, "descriptor")) &&
               byName.count(KS(spec, "owned")) && byName.count(KS(spec, "extent")),
           "consumed-record member is not declared");
      VSet owned;
      owned.add(V(KS(*byName[KS(spec, "owned")], "id")));
      auto c = containerLayout(*record, typeName, {descriptorPointer}, owned, false, G(spec,"predicate") != nullptr);
      const auto &first = c.every[0];
      if (const auto *pathSpec = O(spec).getObject("path")) {
        // L3d (allocator_correspondence): the access path from formal 0 to the receiver.
        // allocator_correspondence.record_spelled: `struct TAG` by its tag; a typedef through its desugared
        // spelling (a typedef chain ends in `struct TAG`), or, for an anonymous struct, its direct record type.
        auto tagged = [&](const std::string &tag) -> const Value * {
          std::vector<const Value *> found;
          for (const auto &d : inner(ast))
            if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") && GS(d, "name") == tag &&
                truthyKey(d, "completeDefinition"))
              found.push_back(&d);
          return found.size() == 1 ? found[0] : nullptr;
        };
        auto recordSpelled = [&](const std::string &t) -> const Value * {
          if (llvm::StringRef(t).starts_with("struct ")) return tagged(t.substr(7));
          // C11 admits a repeated typedef of the same type: every declaration must spell the same type.
          std::vector<const Value *> tds;
          std::set<std::string> spellings;
          for (const auto &d : inner(ast))
            if (is(d, "kind", "TypedefDecl") && GS(d, "name") == t) {
              tds.push_back(&d);
              const auto &ty = K(d, "type");
              spellings.insert(GS(ty, "desugaredQualType").value_or(KS(ty, "qualType")));
            }
          if (tds.empty() || spellings.size() != 1) return nullptr;
          const std::string spelled = *spellings.begin();
          if (llvm::StringRef(spelled).starts_with("struct ") && tagged(spelled.substr(7))) return tagged(spelled.substr(7));
          std::set<std::string> ids;
          for (const auto *td : tds)
            for (const auto &c2 : innerOr(*td))
              if (is(c2, "kind", "RecordType")) ids.insert(KS(K(c2, "decl"), "id"));
          std::vector<const Value *> found;
          for (const auto &d : inner(ast))
            if (is(d, "kind", "RecordDecl") && GS(d, "id") && ids.count(*GS(d, "id")) && truthyKey(d, "completeDefinition"))
              found.push_back(&d);
          return found.size() == 1 ? found[0] : nullptr;
        };
        auto named = [&](const std::string &n) {
          for (const auto &d : inner(ast))
            if (is(d, "kind", "TypedefDecl") && GS(d, "name") == n) return n;
          return "struct " + n;
        };
        const std::string rootType = qual(*params[0]);
        need(llvm::StringRef(rootType).ends_with(" *") && rootType.find("volatile") == std::string::npos &&
                 rootType.find("const") == std::string::npos,
             "access path root is not an unqualified record pointer");
        const Value *current = recordSpelled(rootType.substr(0, rootType.size() - 2));
        std::vector<std::string> levelTypes{rootType.substr(0, rootType.size() - 2)};
        std::vector<const Value *> pathMembers;
        auto packed = [&](const Value &rec) {
          for (const auto &a : innerOr(rec))
            if (is(a, "kind", "PackedAttr") || is(a, "kind", "MaxFieldAlignmentAttr")) return true;
          return false;
        };
        // E2: the embedded (non-pointer, non-array, unqualified) struct members `names` from `rec`.
        auto along = [&](const Value *rec, const llvm::json::Array *names, std::vector<std::string> &ids) -> const Value * {
          if (!names) return rec;
          for (const auto &n : *names) {
            const Value *f = nullptr;
            int count = 0;
            if (rec && is(*rec, "tagUsed", "struct") && !packed(*rec))
              for (const auto &x : innerOr(*rec))
                if (is(x, "kind", "FieldDecl") && GS(x, "name") == n.getAsString()->str()) { f = &x; ++count; }
            const std::string t = f ? KS(K(*f, "type"), "qualType") : std::string();
            // one check per name, as allocator_correspondence.along records it
            const bool plain = count == 1 && !truthyKey(*f, "isBitfield") && t.find('*') == std::string::npos &&
                               t.find('[') == std::string::npos && t.find("const") == std::string::npos &&
                               t.find("volatile") == std::string::npos;
            rec = plain ? recordSpelled(t) : nullptr;
            need(rec && is(*rec, "tagUsed", "struct"), "access path member differs from its declaration");
            ids.push_back(KS(*f, "id"));
          }
          return rec;
        };
        // S1-B (allocator_correspondence.bind_accessor): a definition of this unit whose body is exactly
        // `return (T *)p->member;`, p its only parameter (a pointer to this level's record, possibly const).
        auto bindAccessor = [&](const std::string &accessorName, const Value *f, const Value *rec,
                                const std::string &target, const std::string &member, bool embedded) {
          std::vector<const Value *> defs;
          for (const auto &d : inner(ast)) {
            bool body = false;
            for (const auto &c : innerOr(d)) body = body || kindOf(c) == "CompoundStmt";
            if (is(d, "kind", "FunctionDecl") && GS(d, "name") == accessorName && body) defs.push_back(&d);
          }
          need(defs.size() == 1, "the accessor " + accessorName + " has no single definition in the unit");
          const Value &d = *defs[0];
          std::vector<const Value *> parms;
          const Value *body = nullptr;
          for (const auto &c : innerOr(d)) {
            if (kindOf(c) == "ParmVarDecl") parms.push_back(&c);
            if (kindOf(c) == "CompoundStmt") body = &c;
          }
          auto unparen = [&](const Value *n) { while (n && is(*n, "kind", "ParenExpr")) n = &innerOr(*n)[0]; return n; };
          const std::string pt = parms.size() == 1 ? KS(K(*parms[0], "type"), "qualType") : std::string();
          std::string baseT = llvm::StringRef(pt).ends_with(" *") ? pt.substr(0, pt.size() - 2) : std::string();
          if (llvm::StringRef(baseT).starts_with("const ")) baseT = baseT.substr(6);
          const auto &ret = body ? innerOr(*body) : innerOr(d);
          const Value *r = body && ret.size() == 1 && is(ret[0], "kind", "ReturnStmt") && !innerOr(ret[0]).empty()
                               ? unparen(&innerOr(ret[0])[0]) : nullptr;
          const Value *load = r && is(*r, "kind", "CStyleCastExpr") && is(*r, "castKind", "BitCast") &&
                                      innerOr(*r).size() == 1 ? &innerOr(*r)[0] : nullptr;
          const Value *mem = load && is(*load, "kind", "ImplicitCastExpr") && is(*load, "castKind", "LValueToRValue")
                                 ? unparen(&innerOr(*load)[0]) : nullptr;
          const Value *arg = mem && is(*mem, "kind", "MemberExpr") && truthyKey(*mem, "isArrow") &&
                                     GS(*mem, "referencedMemberDecl") == KS(*f, "id") && !embedded
                                 ? unparen(&innerOr(*mem)[0]) : nullptr;
          const Value *refv = arg && is(*arg, "kind", "ImplicitCastExpr") && is(*arg, "castKind", "LValueToRValue")
                                  ? unparen(&innerOr(*arg)[0]) : nullptr;
          need(parms.size() == 1 && recordSpelled(baseT) != nullptr && recordSpelled(baseT) == rec &&
                   r && qual(*r) == target + " *" && llvm::StringRef(qual(d)).starts_with(target + " *(") &&
                   refv && is(*refv, "kind", "DeclRefExpr") && G(*refv, "referencedDecl") &&
                   GS(K(*refv, "referencedDecl"), "id") == GS(*parms[0], "id"),
               "the accessor " + accessorName + " is not exactly the load of " + member + " cast to " + target + " *");
        };
        const Value *rootRecord = current;  // S1-C: formal 0's record
        for (const auto &step : *pathSpec->getArray("steps")) {
          const auto member = KS(step, "member");
          std::vector<std::string> withinIds;
          current = along(current, O(step).getArray("within"), withinIds);
          need(current && is(*current, "tagUsed", "struct") && !packed(*current),
               "access path member differs from its declaration");
          const Value *f = nullptr;
          if (current)
            for (const auto &x : innerOr(*current))
              if (is(x, "kind", "FieldDecl") && GS(x, "name") == member) f = &x;
          const std::string t = f ? KS(K(*f, "type"), "qualType") : std::string();
          need(f && llvm::StringRef(t).ends_with(" *") && t.find("volatile") == std::string::npos &&
                   !truthyKey(*f, "isBitfield") && !llvm::StringRef(t).ends_with("* const") &&
                   t.find("(*)") == std::string::npos,
               "access path member differs from its declaration");
          const std::string pointee = t.substr(0, t.size() - 2);
          std::string target;
          const bool designated = G(step, "designates") != nullptr;
          if (designated) {
            need(pointee == "void", "an explicit designation applies to a void * member only");
            target = named(KS(step, "designates"));
          } else {
            need(pointee != "void", "a void * path member needs an explicit designation");
            target = pointee;
          }
          need(target.find("const") == std::string::npos && recordSpelled(target) != nullptr,
               "access path step does not designate a complete record");
          if (const auto *a = G(step, "accessor")) {
            const std::string accessorName = a->getAsString() ? a->getAsString()->str() : std::string();
            bindAccessor(accessorName, f, current, target, member, !withinIds.empty());
            entry.accessors[accessorName] = static_cast<int64_t>(entry.path.size());
          }
          entry.path.emplace_back(KS(*f, "id"), target, designated, withinIds);
          levelTypes.push_back(target);
          pathMembers.push_back(f);
          current = recordSpelled(target);
        }
        // E2: each declared member write: an integer member (never a bit-field, qualified, union or packed member)
        // of the path object at its level, its configured byte range disjoint from that object's path member's.
        // Offsets and sizes from the configured compilation's own record layout.
        if (const auto *accesses = O(spec).getArray("accesses"))
          for (const auto &x : *accesses) {
            const auto level = *K(x, "level").getAsInteger();
            std::vector<std::string> ids;
            const Value *rec = along(recordSpelled(levelTypes[static_cast<size_t>(level)]), O(x).getArray("within"), ids);
            const Value *f = nullptr;
            int count = 0;
            if (rec && is(*rec, "tagUsed", "struct") && !packed(*rec))
              for (const auto &y : innerOr(*rec))
                if (is(y, "kind", "FieldDecl") && GS(y, "name") == KS(x, "member")) { f = &y; ++count; }
            static const std::set<std::string> integers{"_Bool", "char", "signed char", "unsigned char", "short",
                                                        "unsigned short", "int", "unsigned int", "long",
                                                        "unsigned long", "long long", "unsigned long long"};
            const std::string t = f ? KS(K(*f, "type"), "qualType") : std::string();
            const bool read = is(x, "access", "read");
            const std::string plain = f ? GS(K(*f, "type"), "desugaredQualType").value_or(t) : std::string();
            need(count == 1 && !truthyKey(*f, "isBitfield") && t.find("const") == std::string::npos &&
                     t.find("volatile") == std::string::npos &&
                     (integers.count(plain) || (read && llvm::StringRef(plain).starts_with("enum "))),
                 "member access differs from its declaration");
            if (read) {  // S2: a read changes no storage: no disjointness to check
              entry.memberReads.emplace_back(level, ids, KS(*f, "id"));
              continue;
            }
            need(true, "member access layout unavailable");  // (the configured layout is this compilation's)
            const auto &step = (*pathSpec->getArray("steps"))[static_cast<size_t>(level)];
            auto dotted = [](const Value &o) {
              std::string out;
              if (const auto *w = O(o).getArray("within"))
                for (const auto &n : *w) out += n.getAsString()->str() + ".";
              return out + KS(o, "member");
            };
            const std::string written = dotted(x), held = dotted(step);
            const auto *levelRecord = recordOf(*recordSpelled(levelTypes[static_cast<size_t>(level)]));
            const int64_t at = offsetOf(levelRecord, levelTypes[static_cast<size_t>(level)], written);
            const int64_t heldAt = offsetOf(levelRecord, levelTypes[static_cast<size_t>(level)], held);
            const int64_t width = ctx.getTypeSizeInChars(field(*f)->getType()).getQuantity();
            const int64_t heldWidth =
                ctx.getTypeSizeInChars(field(*pathMembers[static_cast<size_t>(level)])->getType()).getQuantity();
            need(at + width <= heldAt || heldAt + heldWidth <= at, "a member write overlaps the access path's storage");
            entry.memberWrites.emplace_back(level, ids, KS(*f, "id"));
            entry.footprints.push_back(llvm::json::Object{{"level", level}, {"member", written}, {"offset", at},
                                                          {"size", width}, {"path_member", held},
                                                          {"path_offset", heldAt}, {"path_size", heldWidth}});
          }
        // S2 (allocator_correspondence): imported read-only calls `int f(T *)` or `int f(const T *)` of the path
        // object at the declared level, declared in this unit.
        if (const auto *imports = O(spec).getArray("imports"))
          for (const auto &x : *imports) {
            const auto level = *K(x, "argument").getAsInteger();
            const std::string t = levelTypes[static_cast<size_t>(level)];
            std::vector<const Value *> decls;
            for (const auto &d : inner(ast))
              if (is(d, "kind", "FunctionDecl") && GS(d, "name") == KS(x, "function")) decls.push_back(&d);
            bool typed = !decls.empty();
            for (const auto *d : decls) typed = typed && (qual(*d) == "int (" + t + " *)" || qual(*d) == "int (const " + t + " *)");
            need(typed, "imported call differs from its declaration");
            entry.imported[KS(x, "function")] = level;
          }
        if (conditionSpec) {
          // S1-C (allocator_correspondence): the condition's member: a `void *` member of formal 0's record (never
          // embedded), designating a complete record, read through its bound accessor, the tested value of exactly
          // that pointer type. A non-null condition is the path's first step; a null one never is.
          const Value *cField = nullptr;
          int cCount = 0;
          if (rootRecord)
            for (const auto &x : innerOr(*rootRecord))
              if (is(x, "kind", "FieldDecl") && GS(x, "name") == GS(*conditionSpec, "member")) { cField = &x; ++cCount; }
          if (cCount != 1) cField = nullptr;
          need(cField && KS(K(*cField, "type"), "qualType") == "void *" && !truthyKey(*cField, "isBitfield") &&
                   !packed(*rootRecord),
               "the condition member differs from its declaration");
          const std::string cTarget = named(KS(*conditionSpec, "designates"));
          need(cTarget.find("const") == std::string::npos && recordSpelled(cTarget) != nullptr,
               "the condition does not designate a complete record");
          bindAccessor(KS(*conditionSpec, "accessor"), cField, rootRecord, cTarget, KS(*conditionSpec, "member"), false);
          need(qual(*conditionVar) == cTarget + " *", "the condition value's type differs from its designation");
          const auto &firstStep = (*pathSpec->getArray("steps"))[0];
          if (O(*conditionSpec).getBoolean("null").value_or(false))
            need(std::get<0>(entry.path[0]) != KS(*cField, "id"), "a null condition contradicts the path's first-step premise");
          else
            need(std::get<0>(entry.path[0]) == KS(*cField, "id") && GS(firstStep, "designates") == GS(*conditionSpec, "designates") &&
                     GS(firstStep, "accessor") == GS(*conditionSpec, "accessor") && !G(firstStep, "within"),
                 "a non-null condition is not the path's first step");
        }
        entry.pathNullable = pathSpec->getBoolean("nullable").value_or(false);
        need(first[1] == V(KS(spec, "first_member")) && first[2] == V(0) &&
                 std::get<1>(entry.path.back()) == KS(K(*byName[KS(spec, "first_member")], "type"), "qualType"),
             "formal is not the container's first member at offset 0");
      } else if (direct) {
        // E2d: the formal designates the container record itself: `T *`, or `const T *` for a shared loan only.
        const auto rq = qual(*params[0]);
        need(rq == typeName + " *" || rq == "const " + typeName + " *",
             "direct receiver is not a pointer to the container record");
        need(!llvm::StringRef(rq).starts_with("const ") || is(spec, "mode", "shared"),
             "a const direct receiver admits only a shared loan");
        entry.constReceiver = llvm::StringRef(rq).starts_with("const ");
      } else
      need(first[1] == V(KS(spec, "first_member")) && first[2] == V(0) &&
               qual(*params[0]) == KS(K(*byName[KS(spec, "first_member")], "type"), "qualType") + " *",
           "formal is not the container's first member at offset 0");
      auto di = modeledIndex(c.ids, V(KS(*byName[KS(spec, "descriptor")], "id")));
      auto oi = modeledIndex(c.ids, V(KS(*byName[KS(spec, "owned")], "id")));
      auto ei = modeledIndex(c.ids, V(KS(*byName[KS(spec, "extent")], "id")));
      need(di && oi && ei, "consumed-record member is not modeled");
      need(c.members[static_cast<size_t>(*di)][0] == V("desc") && qual(*byName[KS(spec, "extent")]) == "size_t",
           "consumed-record member kinds differ from contract");
      const auto receiver = KS(*params[0], "id");
      if (G(spec,"predicate")) {
        // Reconstruct from the configured AST, independent of the lowerer.
        auto require = [](bool ok) { if (!ok) refuse("invalid scalar field predicate"); };
        require(direct && entry.constReceiver && params.size() == 1 && scalarResult &&
                is(spec,"mode","shared") && ctx.getCharWidth() == 8 && ctx.getTypeSize(ctx.IntTy) == 32 &&
                kindOf(child(body)) == "ReturnStmt");
        auto cast = [&](const Value &x, const char *kind, const std::string &type) -> const Value & {
          require(is(x,"kind","ImplicitCastExpr") && is(x,"castKind",kind) && qual(x) == type);
          return child(x);
        };
        auto root = [&](const Value &x) {
          const auto &d = cast(x,"LValueToRValue",qual(*params[0]));
          require(is(d,"kind","DeclRefExpr") && KS(K(d,"referencedDecl"),"id") == receiver);
        };
        const auto &expr = child(child(body));
        const auto op = KS(expr,"opcode");
        require(op == "&&" || op == "||");
        entry.conjunction = op == "&&";
        std::string plan = entry.conjunction ? "all" : "any";
        auto flatten = [&](auto &&self, const Value &a, unsigned depth) -> void {
          if (is(a,"kind","BinaryOperator") && GS(a,"opcode") == op && depth < 3) {
            require(qual(a) == "int" && inner(a).size() == 2);
            self(self,inner(a)[0],depth+1);
            self(self,inner(a)[1],3);
            return;
          }
          if (qual(a) == qual(*params[0])) {
            require(entry.predicate.empty() && entry.conjunction);
            root(a);
            entry.pathNullable = true;
            entry.predicate.emplace_back("live",&a);
            plan += ",live";
            return;
          }
          const auto *x = &a;
          const Value *named = nullptr;
          std::string token = "nz:";
          if (is(a,"kind","BinaryOperator")) {
            require((is(a,"opcode","==") || is(a,"opcode","!=")) && qual(a) == "int" && inner(a).size() == 2);
            const auto &rhs = inner(a)[1];
            if (kindOf(rhs) == "IntegerLiteral") {
              require(qual(rhs) == "int" && is(rhs,"value","0"));
              x = &inner(a)[0];
              token = is(a,"opcode","==") ? "eq0:" : "ne0:";
            } else {
              x = &cast(inner(a)[0],"IntegralCast","unsigned int");
              named = &cast(rhs,"IntegralCast","unsigned int");
              require(kindOf(*named) == "DeclRefExpr" && qual(*named) == "int");
              token = is(a,"opcode","==") ? "eq:" : "ne:";
            }
          } else if (is(a,"kind","UnaryOperator")) {
            require(is(a,"opcode","!") && qual(a) == "int");
            x = &child(a);
            token = "zero:";
          }
          const auto &m = cast(*x,"LValueToRValue",qual(*x));
          require(kindOf(m) == "MemberExpr" && truthyKey(m,"isArrow"));
          root(child(m));
          const auto name = KS(m,"name");
          require(byName.count(name));
          const auto &decl = *byName.at(name);
          const auto *fd = field(decl);
          require(fd && KS(decl,"id") == KS(m,"referencedMemberDecl") && qual(decl) == qual(*x) &&
                  qual(m) == "const " + qual(decl) && !fd->getType().hasQualifiers() &&
                  ctx.getTypeSize(fd->getType()) == 32 && ctx.getFieldOffset(fd)%32 == 0);
          token += name + "@" + std::to_string(ctx.getFieldOffset(fd)/8);
          if (named) {
            const auto *et = fd->getType()->getAs<clang::EnumType>();
            const auto *ed = et ? et->getDecl()->getDefinition() : nullptr;
            require(ed && !ed->isFixed() && !ed->hasAttrs() && G(K(decl,"type"),"typeAliasDeclId") &&
                    ctx.hasSameType(ed->getIntegerType(),ctx.UnsignedIntTy));
            bool found = false;
            for (const auto *d : ed->enumerators()) {
              require(!d->getInitExpr() && ctx.hasSameType(d->getType(),ctx.IntTy) && !d->hasAttrs());
              if (NodeIndex::id(d) == KS(K(*named,"referencedDecl"),"id")) {
                found = true;
                token += ":" + d->getNameAsString() + "=" + std::to_string(d->getInitVal().getZExtValue());
              }
            }
            require(found);
          } else require(qual(decl) == "int" && ctx.hasSameType(fd->getType(),ctx.IntTy));
          plan += "," + token;
          entry.predicate.emplace_back(token,&a);
        };
        flatten(flatten,expr,0);
        require(entry.predicate.size() >= 2 && GS(spec,"predicate") == plan);
      }
      // L3c (allocator_correspondence): the receiver's premised interface. Its base is one complete struct of
      // function pointers only; the contract binds every member, by name, to a provider id.
      if (const auto *iface = O(spec).getObject("interface")) {
        need(true, "interface layout unavailable");
        const auto &baseType = K(*byName[KS(spec, "first_member")], "type");
        const std::string plain = GS(baseType, "desugaredQualType").value_or(KS(baseType, "qualType"));
        need(llvm::StringRef(plain).starts_with("struct ") && plain.find('*') == std::string::npos,
             "interface base is not a struct");
        std::vector<const Value *> bases;
        for (const auto &d : inner(ast))
          if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") && GS(d, "name") == plain.substr(7) &&
              truthyKey(d, "completeDefinition"))
            bases.push_back(&d);
        need(bases.size() == 1, "interface base is not uniquely declared");
        std::vector<const Value *> baseFields;
        for (const auto &f : innerOr(*bases[0]))
          if (!is(f, "kind", "FullComment")) baseFields.push_back(&f);
        const auto *slotMap = iface->getObject("slots");
        bool fp = !baseFields.empty() && slotMap;
        std::set<std::string> names, declared;
        for (const auto *f : baseFields) {
          fp = fp && is(*f, "kind", "FieldDecl") && GS(*f, "name") && !GS(*f, "name")->empty() &&
               !truthyKey(*f, "isBitfield") &&
               GS(K(*f, "type"), "desugaredQualType").value_or(qual(*f)).find("(*)(") != std::string::npos;
          if (const auto nm = GS(*f, "name")) names.insert(*nm);
        }
        if (slotMap)
          for (const auto &kv : *slotMap) declared.insert(kv.first.str());
        need(fp && names == declared, "interface slots differ from the base's function-pointer members");
        entry.hasInterface = true;
        entry.table = containerSize(*bases[0], KS(baseType, "qualType"));
        for (const auto *f : baseFields)
          entry.slots[KS(*f, "id")] = {KS(*f, "name"),
                                       offsetOf(recordOf(*record), typeName, KS(spec, "first_member") + "." + KS(*f, "name")),
                                       *slotMap->getInteger(KS(*f, "name"))};
      }
      // L3d (allocator_correspondence.path_level): the access-path level an expression's value designates.
      pathLevel = [&, receiver](const Value &x0) -> std::optional<int64_t> {
        const Value *x = &x0;
        while (is(*x, "kind", "ParenExpr")) x = &innerOr(*x)[0];
        if (is(*x, "kind", "CallExpr") && innerOr(*x).size() == 2) {
          // S1-B: a call of a bound accessor of step k on the level-k value: the level-(k+1) value
          const Value &callee = strip(innerOr(*x)[0], {"FunctionToPointerDecay"});
          const bool fn = is(callee, "kind", "DeclRefExpr") && G(callee, "referencedDecl") &&
                          is(K(callee, "referencedDecl"), "kind", "FunctionDecl");
          const auto name = fn ? GS(K(callee, "referencedDecl"), "name") : std::nullopt;
          if (!name || !entry.accessors.count(*name)) return std::nullopt;
          const int64_t k = entry.accessors.at(*name);
          const Value *a = &innerOr(*x)[1];
          while (is(*a, "kind", "ParenExpr")) a = &innerOr(*a)[0];
          if (is(*a, "kind", "ImplicitCastExpr") && is(*a, "castKind", "NoOp")) {  // T * to const T *
            a = &innerOr(*a)[0];
            while (is(*a, "kind", "ParenExpr")) a = &innerOr(*a)[0];
          }
          const auto l = pathLevel(*a);
          return l && *l == k ? std::optional<int64_t>(k + 1) : std::nullopt;
        }
        if (!is(*x, "kind", "ImplicitCastExpr") || innerOr(*x).size() != 1) return std::nullopt;
        const Value *sub = &innerOr(*x)[0];
        while (is(*sub, "kind", "ParenExpr")) sub = &innerOr(*sub)[0];
        const auto steps = static_cast<int64_t>(entry.path.size());
        if (is(*x, "castKind", "BitCast")) {
          if (!is(*sub, "kind", "ImplicitCastExpr") || !is(*sub, "castKind", "LValueToRValue")) return std::nullopt;
          const auto k = stepLevel(innerOr(*sub)[0]);
          if (!k || !std::get<2>(entry.path[*k]) || qual(*x) != std::get<1>(entry.path[*k]) + " *")
            return std::nullopt;
          return *k + 1;
        }
        if (!is(*x, "castKind", "LValueToRValue")) return std::nullopt;
        if (is(*sub, "kind", "DeclRefExpr")) {
          const auto d = G(*sub, "referencedDecl") ? GS(K(*sub, "referencedDecl"), "id") : std::nullopt;
          if (d && *d == receiver) return 0;
          if (d && entry.pathLocals.count(*d)) return entry.pathLocals.at(*d);
          return std::nullopt;
        }
        if (is(*sub, "kind", "MemberExpr")) {
          const auto k = stepLevel(*sub);
          if (!k || *k >= steps || std::get<2>(entry.path[*k])) return std::nullopt;
          return *k + 1;
        }
        return std::nullopt;
      };
      // E2 (allocator_correspondence.chain_base): the base object of `X->w1…member` (an arrow into X, then dots).
      chainBase = [](const Value &m0, const std::vector<std::string> &within, const std::string &member) -> const Value * {
        const Value *m = &m0;
        while (is(*m, "kind", "ParenExpr")) m = &innerOr(*m)[0];
        if (!is(*m, "kind", "MemberExpr") || GS(*m, "referencedMemberDecl") != member || innerOr(*m).empty())
          return nullptr;
        if (within.empty()) return truthyKey(*m, "isArrow") ? &innerOr(*m)[0] : nullptr;
        if (truthyKey(*m, "isArrow")) return nullptr;
        const Value *base = &innerOr(*m)[0];
        for (size_t i = within.size(); i-- > 0;) {
          while (is(*base, "kind", "ParenExpr")) base = &innerOr(*base)[0];
          if (!is(*base, "kind", "MemberExpr") || GS(*base, "referencedMemberDecl") != within[i] ||
              truthyKey(*base, "isArrow") != (i == 0) || innerOr(*base).empty())
            return nullptr;
          base = &innerOr(*base)[0];
        }
        return base;
      };
      stepLevel = [&](const Value &m) -> std::optional<int64_t> {
        for (size_t k = 0; k < entry.path.size(); ++k)
          if (const auto *b = chainBase(m, std::get<3>(entry.path[k]), std::get<0>(entry.path[k])))
            if (pathLevel(*b) == std::optional<int64_t>(static_cast<int64_t>(k))) return static_cast<int64_t>(k);
        return std::nullopt;
      };
      auto declaredRead = [&](const Value &e) {
        for (const auto &[level, within, member] : entry.memberReads)
          if (const auto *b = chainBase(e, within, member))
            if (pathLevel(*b) == std::optional<int64_t>(level)) return true;
        return false;
      };
      auto importedCall = [&](const Value &e0) {
        const auto &e = strip(e0);
        if (kindOf(e) != "CallExpr" || innerOr(e).size() != 2) return false;
        const auto &callee = strip(innerOr(e)[0], {"FunctionToPointerDecay"});
        if (kindOf(callee) != "DeclRefExpr" || !G(callee, "referencedDecl") ||
            !is(K(callee, "referencedDecl"), "kind", "FunctionDecl"))
          return false;
        const auto name = GS(K(callee, "referencedDecl"), "name");
        if (!name || !entry.imported.count(*name)) return false;
        return pathLevel(strip(innerOr(e)[1], {"NoOp"})) == std::optional<int64_t>(entry.imported.at(*name));
      };
      auto unmodelledAtom = [=](const Value &e) {
        const auto &x = strip(e, {"LValueToRValue", "IntegralCast", "IntegralToBoolean"});
        return declaredRead(x) || importedCall(x);
      };
      auto constantOperand = [](const Value &e0) {
        const Value *e = &strip(e0, {"IntegralCast", "LValueToRValue"});
        if (kindOf(*e) == "UnaryOperator" && KS(*e, "opcode") == "-") e = &strip(child(*e), {"IntegralCast"});
        return kindOf(*e) == "IntegerLiteral" ||
               (kindOf(*e) == "DeclRefExpr" && G(*e, "referencedDecl") &&
                is(K(*e, "referencedDecl"), "kind", "EnumConstantDecl"));
      };
      unmodelled = [&, unmodelledAtom, constantOperand](const Value &e0) -> bool {
        if (entry.memberReads.empty() && entry.imported.empty()) return false;
        const auto &e = strip(e0, {"IntegralToBoolean"});
        if (kindOf(e) == "UnaryOperator" && KS(e, "opcode") == "!") return unmodelled(child(e));
        if (kindOf(e) == "BinaryOperator") {
          const auto op = KS(e, "opcode");
          const auto &in = innerOr(e);
          if (in.size() != 2) return false;
          if (op == "||" || op == "&&") return unmodelled(in[0]) && unmodelled(in[1]);
          if (op == "==" || op == "!=" || op == "<" || op == "<=" || op == ">" || op == ">=")
            return (unmodelledAtom(in[0]) && constantOperand(in[1])) || (constantOperand(in[0]) && unmodelledAtom(in[1]));
          return false;
        }
        return unmodelledAtom(e);
      };
      unmodelledUses = [&, declaredRead, importedCall](const Value &n) -> int64_t {
        int64_t here = declaredRead(n) || importedCall(n);
        for (const auto &c2 : innerOr(n)) here += unmodelledUses(c2);
        return here;
      };
      declaredWrite = [&](const Value &lhs) {
        for (const auto &[level, within, member] : entry.memberWrites)
          if (const auto *b = chainBase(lhs, within, member))
            if (pathLevel(*b) == std::optional<int64_t>(level)) return true;
        return false;
      };
      auto recvLoad = [&, receiver](const Value &x) {
        if (!entry.path.empty()) return pathLevel(x) == std::optional<int64_t>(static_cast<int64_t>(entry.path.size()));
        const auto &in = innerOr(x);
        return is(x, "kind", "ImplicitCastExpr") && is(x, "castKind", "LValueToRValue") && in.size() == 1 &&
               is(in[0], "kind", "DeclRefExpr") && G(in[0], "referencedDecl") &&
               GS(K(in[0], "referencedDecl"), "id") == receiver;
      };
      // `R->f(R, …)`: no direct callee; the callee the receiver formal's own slot, read through an arrow;
      // the first argument the receiver formal.
      dispatchCall = [&, recvLoad](const Value &n) -> const std::tuple<std::string, int64_t, int64_t> * {
        if (!is(n, "kind", "CallExpr") || innerOr(n).size() < 2) return nullptr;
        const auto &callee = innerOr(n)[0];
        const bool load = is(callee, "kind", "ImplicitCastExpr") && is(callee, "castKind", "LValueToRValue") &&
                          innerOr(callee).size() == 1;
        if (!load) return nullptr;
        const auto &m = innerOr(callee)[0];
        if (!is(m, "kind", "MemberExpr") || !truthyKey(m, "isArrow") || innerOr(m).empty() || !recvLoad(innerOr(m)[0]) ||
            !recvLoad(innerOr(n)[1]))
          return nullptr;
        const auto member = GS(m, "referencedMemberDecl");
        need(entry.hasInterface && member && entry.slots.count(*member),
             "unsupported indirect call: the callee must be the receiver's own interface slot");
        return &entry.slots.at(*member);
      };
      std::function<int64_t(const Value &)> dispatches = [&](const Value &x) -> int64_t {
        int64_t n = dispatchCall(x) != nullptr;
        for (const auto &c : innerOr(x)) n += dispatches(c);
        return n;
      };
      // M1: `g(x, …)`, g a declared direct callee (a function, by declaration), x the access path's value at the
      // declared level (the receiver at the path's length).
      std::map<std::string, std::pair<int64_t, int64_t>> calls_;  // function -> (id, argument level)
      if (const auto *list = O(spec).getArray("calls"))
        for (const auto &x : *list)
        {
          calls_[KS(x, "function")] = {*K(x, "id").getAsInteger(), *K(x, "argument").getAsInteger()};
          if (O(x).getBoolean("nullable").value_or(false)) nullableCallIds.insert(*K(x, "id").getAsInteger());
        }
      directCall = [&, calls_](const Value &n) -> std::optional<int64_t> {
        if (!is(n, "kind", "CallExpr") || innerOr(n).size() < 2 || calls_.empty()) return std::nullopt;
        const auto &callee = strip(innerOr(n)[0], {"FunctionToPointerDecay"});
        if (kindOf(callee) != "DeclRefExpr" || !G(callee, "referencedDecl") ||
            !is(K(callee, "referencedDecl"), "kind", "FunctionDecl"))
          return std::nullopt;
        const auto name = GS(K(callee, "referencedDecl"), "name");
        if (!name || !calls_.count(*name)) return std::nullopt;
        const auto &c = calls_.at(*name);
        const auto at = entry.path.empty() ? std::nullopt : pathLevel(innerOr(n)[1]);
        need(at == std::optional<int64_t>(c.second),
             "unsupported direct call: the first argument must be the access path's value at the declared level");
        return c.first;
      };
      std::function<int64_t(const Value &)> directs = [&](const Value &x) -> int64_t {
        int64_t n = directCall(x).has_value();
        for (const auto &c : innerOr(x)) n += directs(c);
        return n;
      };
      int64_t dispatchUses = 0;
      if (!entry.path.empty()) {
        // L3d: the path's locals, in declaration order (each a single-assignment local of the path type).
        const auto &firstType = KS(K(*byName[KS(spec, "first_member")], "type"), "qualType");
        std::function<void(const Value &)> declare = [&](const Value &n) {
          if (is(n, "kind", "DeclStmt") && innerOr(n).size() == 1) {
            const auto &v = innerOr(n)[0];
            if (is(v, "kind", "VarDecl") && G(v, "init") && !truthyKey(v, "storageClass")) {
              const auto k = pathLevel(innerOr(v)[0]);
              if (k && *k > 0) {
                const auto want = (*k == static_cast<int64_t>(entry.path.size()) ? firstType
                                                                                 : std::get<1>(entry.path[*k - 1])) + " *";
                need(qual(v) == want, "an access-path local's type differs from the path's");
                entry.pathLocals[KS(v, "id")] = *k;
              }
            }
          }
          for (const auto &c2 : innerOr(n)) declare(c2);
        };
        declare(body);
        std::function<int64_t(const Value &)> pathRefs = [&](const Value &n) -> int64_t {
          int64_t here = 0;
          if (is(n, "kind", "DeclRefExpr") && G(n, "referencedDecl")) {
            const auto d = GS(K(n, "referencedDecl"), "id");
            here = d && (*d == receiver || entry.pathLocals.count(*d));
          }
          for (const auto &c2 : innerOr(n)) here += pathRefs(c2);
          return here;
        };
        std::function<int64_t(const Value &)> tests = [&](const Value &n) -> int64_t {
          if (is(n, "kind", "IfStmt")) {
            const auto &cond = innerOr(n)[0];
            const auto &t = strip(cond);
            const bool negated = kindOf(t) == "UnaryOperator" && KS(t, "opcode") == "!";
            const auto &operand = negated ? strip(child(t)) : t;
            int64_t here = recvLoad(operand) || recvLoad(cond) ||
                           (kindOf(cond) == "UnaryOperator" && KS(cond, "opcode") == "!" && recvLoad(child(cond)));
            const auto &in = innerOr(n);
            for (size_t j = 1; j < in.size(); ++j) here += tests(in[j]);
            return here;
          }
          int64_t here = 0;
          for (const auto &c2 : innerOr(n)) here += tests(c2);
          return here;
        };
        dispatchUses = 2 * dispatches(body);
        // Every read of the path is a path local's initializer, a null test of the receiver, or a dispatch's
        // slot read or first argument: no write, address, cast or other use of any path object.
        std::function<int64_t(const Value &)> writes = [&](const Value &n) -> int64_t {
          int64_t here = is(n, "kind", "BinaryOperator") && KS(n, "opcode") == "=" && !innerOr(n).empty() &&
                         declaredWrite(innerOr(n)[0]);
          for (const auto &c2 : innerOr(n)) here += writes(c2);
          return here;
        };
        const int64_t directUses = directs(body);  // (its checks recorded here, as the Python sum evaluates it last)
        need(pathRefs(body) == static_cast<int64_t>(entry.pathLocals.size()) + tests(body) + dispatchUses + writes(body) +
                 unmodelledUses(body) + directUses,
             "access path used other than by its admitted reads");
        dispatchUses = countUses(body, receiver);
      } else if (entry.direct) {
        // DC1: every use of a direct receiver is the base of an arrow member access.
        std::function<int64_t(const Value &)> arrowUses = [&](const Value &x) -> int64_t {
          int64_t here = 0;
          if (is(x, "kind", "MemberExpr") && truthyKey(x, "isArrow") && !innerOr(x).empty()) {
            const Value *b = &innerOr(x)[0];
            if (is(*b, "kind", "ImplicitCastExpr") && is(*b, "castKind", "LValueToRValue") && !innerOr(*b).empty())
              b = &innerOr(*b)[0];
            here = is(*b, "kind", "DeclRefExpr") && G(*b, "referencedDecl") &&
                   GS(K(*b, "referencedDecl"), "id") == receiver;
          }
          for (const auto &c : innerOr(x)) here += arrowUses(c);
          return here;
        };
        need(countUses(body, receiver) == arrowUses(body) + (entry.pathNullable ? 1 : 0), "direct receiver used other than by member access");
        dispatchUses = 0;
      } else {
        dispatchUses = 2 * dispatches(body);
        // A borrowed receiver may also be left unused, or only discarded by a void cast; each dispatch
        // through it uses it twice (its slot read and its first argument).
        need(countUses(body, receiver) - dispatchUses == 1 || (borrowing && countUses(body, receiver) == dispatchUses),
             "receiver formal used other than by its downcast");
      }
      // An unnamed borrowed receiver: the body never downcasts it, so the premised child
      // state is chosen at entry (as the graph side does), not at the downcast.
      std::function<int64_t(const Value &)> discardedUses = [&](const Value &x) -> int64_t {
        // S1-A (allocator_correspondence): `(void)g(…)` discards a call's result, not the receiver
        if (is(x, "kind", "CStyleCastExpr") && is(x, "castKind", "ToVoid") && !innerOr(x).empty() &&
            !is(strip(innerOr(x)[0], {}), "kind", "CallExpr"))
          return countUses(x, receiver);
        int64_t n = 0;
        for (const auto &c : innerOr(x)) n += discardedUses(c);
        return n;
      };
      entry.unnamed = borrowing && !entry.direct && countUses(body, receiver) == discardedUses(body) + dispatchUses;
      if (!entry.inputs.empty()) {
        // A declared formal may only be discarded by a void cast.
        bool discardedOnly = true;
        for (const auto &decl : entry.inputs) {
          if (entry.inputKind[decl] == "size") continue;  // M2c: a `size` formal's uses are scalar operands
          std::function<int64_t(const Value &)> discards = [&](const Value &x) -> int64_t {
            // S1-A (allocator_correspondence): `(void)g(…)` discards a call's result, its arguments no discard
            if (is(x, "kind", "CStyleCastExpr") && is(x, "castKind", "ToVoid") && !innerOr(x).empty() &&
                !is(strip(innerOr(x)[0], {}), "kind", "CallExpr"))
              return countUses(x, decl);
            int64_t n = 0;
            for (const auto &c : innerOr(x)) n += discards(c);
            return n;
          };
          // M5: also the source operand of a copy, when its region is declared.
          std::function<int64_t(const Value &)> copySources = [&](const Value &x) -> int64_t {
            if (copyCall(x)) {
              const auto &in = inner(x);
              const auto &source = strip(in[2], {"BitCast", "LValueToRValue", "NoOp"});
              int64_t n = entry.regionSources.count(decl) && kindOf(source) == "DeclRefExpr" &&
                          KS(K(source, "referencedDecl"), "id") == decl;
              for (size_t i = 0; i < in.size(); ++i)
                if (i != 2) n += copySources(in[i]);
              return n;
            }
            int64_t n = 0;
            for (const auto &c : innerOr(x)) n += copySources(c);
            return n;
          };
          // L3c: also a dispatch argument, unchanged.
          std::function<int64_t(const Value &)> dispatchSources = [&](const Value &x) -> int64_t {
            if (dispatchCall(x) || directCall(x)) {
              int64_t n = 0;
              const auto &in = inner(x);
              for (size_t i = 2; i < in.size(); ++i) {
                const auto &a = strip(in[i], {"LValueToRValue"});
                n += kindOf(a) == "DeclRefExpr" && G(a, "referencedDecl") && GS(K(a, "referencedDecl"), "id") == decl;
              }
              return n;
            }
            int64_t n = 0;
            for (const auto &c : innerOr(x)) n += dispatchSources(c);
            return n;
          };
          discardedOnly = discardedOnly && countUses(body, decl) == discards(body) + copySources(body) + dispatchSources(body);
        }
        need(discardedOnly, "provider formal outside its admitted use");
      }
      // E2: a value formal is used only as the value of declared member writes.
      for (const auto &decl : entry.valueFormals) {
        std::function<int64_t(const Value &)> writeValues = [&](const Value &n) -> int64_t {
          if (is(n, "kind", "BinaryOperator") && KS(n, "opcode") == "=" && innerOr(n).size() == 2 &&
              declaredWrite(innerOr(n)[0])) {
            const auto &v = writeValue(innerOr(n)[1]);
            return kindOf(v) == "DeclRefExpr" && G(v, "referencedDecl") && GS(K(v, "referencedDecl"), "id") == decl;
          }
          int64_t here = 0;
          for (const auto &c2 : innerOr(n)) here += writeValues(c2);
          return here;
        };
        need(countUses(body, decl) == writeValues(body), "provider formal outside its admitted use");
      }
      entry.spec = &spec;
      entry.typeName = typeName;
      entry.row = c.row;
      entry.members = c.members;
      entry.modeled = c.ids;
      entry.descriptor = *di;
      entry.owned = *oi;
      entry.extent = *ei;
      entry.receiver = receiver;
      entry.size = containerSize(*record, typeName);
      // Symbolic scalar entry values (M2b): each a declared, modeled size_t member, by ordinal.
      if (const auto *names = O(spec).getArray("scalars"); names && !names->empty()) {
        bool ok = true;
        const auto ordinal = [&](const Value &name) -> std::optional<int64_t> {
          const auto n = name.getAsString();
          if (!n || !byName.count(n->str())) return std::nullopt;
          return modeledIndex(c.ids, V(KS(*byName[n->str()], "id")));
        };
        for (const auto &x : *names) {
          const auto i = ordinal(x);
          ok = ok && i && qual(*byName[x.getAsString()->str()]) == "size_t";
          if (ok) entry.scalarMembers.push_back(*i);
        }
        need(ok, "entry scalar member differs from its contract");
        if (const auto *list = O(spec).getArray("relations"))
          for (const auto &r : *list) {
            const auto &le = *O(r).getArray("le");
            const auto a = std::to_string(*ordinal(le[0])), b = std::to_string(*ordinal(le[1]));
            if (O(r).get("if_positive"))
              entry.relationRows.push_back({"entry_relation", "le_if_positive",
                                            std::to_string(*ordinal(*O(r).get("if_positive"))), a, b});
            else
              entry.relationRows.push_back({"entry_relation", "le", a, b});
          }
        // M4: exit relations over declared scalars, and the initialized-prefix member.
        if (const auto *list = O(spec).getArray("exit_relations"))
          for (const auto &r : *list) {
            const auto &le = *O(r).getArray("le");
            const auto a = std::to_string(*ordinal(le[0])), b = std::to_string(*ordinal(le[1]));
            if (O(r).get("if_positive"))
              entry.exitRows.push_back({"exit_relation", "le_if_positive",
                                        std::to_string(*ordinal(*O(r).get("if_positive"))), a, b});
            else
              entry.exitRows.push_back({"exit_relation", "le", a, b});
          }
        if (const auto *m = O(spec).get("initialized"))
          entry.initializedRows.push_back({"entry_initialized", std::to_string(*ordinal(*m))});
      }
      entry.arith = !entry.scalarMembers.empty() || !entry.sizeInputs.empty();
    } else if (factory) {
      const auto &spec = K(caller, "parameter");
      {
        bool ok = specKeys(spec) == std::set<std::string>{"allocator", "discarded", "input", "container", "first_member",
                                                         "alignment", "descriptor", "owned", "extent"};
        if (ok) {
          std::vector<int64_t> all{*O(spec).getInteger("allocator")};
          for (const auto &d : A(K(spec, "discarded"))) all.push_back(*d.getAsInteger());
          const auto input = O(spec).getInteger("input");
          if (!input) structural();
          if (*input >= 0) all.push_back(*input);
          std::sort(all.begin(), all.end());
          std::vector<int64_t> range;
          for (size_t k = 0; k < params.size(); ++k) range.push_back(static_cast<int64_t>(k));
          ok = all == range;
          if (ok) {
            const auto alloc = *O(spec).getInteger("allocator");
            ok = qual(*params[static_cast<size_t>(alloc)]) == descriptorPointer;
          }
        }
        need(ok, "factory declaration differs from its exported-record contract");
      }
      auto [record, typeName] = resolveContainer(spec, "exported");
      auto byName = fieldsByName(*record);
      need(byName.count(KS(spec, "first_member")) && byName.count(KS(spec, "descriptor")) &&
               byName.count(KS(spec, "owned")) && byName.count(KS(spec, "extent")),
           "exported-record member is not declared");
      VSet owned;
      owned.add(V(KS(*byName[KS(spec, "owned")], "id")));
      auto c = containerLayout(*record, typeName, {descriptorPointer}, owned, true);
      const auto &first = c.every[0];
      need(first[1] == V(KS(spec, "first_member")) && first[2] == V(0) &&
               llvm::StringRef(qual(fn)).starts_with(KS(K(*byName[KS(spec, "first_member")], "type"), "qualType") + " *("),
           "result is not the container's first member at offset 0");
      auto di = modeledIndex(c.ids, V(KS(*byName[KS(spec, "descriptor")], "id")));
      auto oi = modeledIndex(c.ids, V(KS(*byName[KS(spec, "owned")], "id")));
      auto ei = modeledIndex(c.ids, V(KS(*byName[KS(spec, "extent")], "id")));
      need(di && oi && ei, "exported-record member is not modeled");
      need(c.members[static_cast<size_t>(*di)][0] == V("desc") && qual(*byName[KS(spec, "extent")]) == "size_t",
           "exported-record member kinds differ from contract");
      for (const auto &d : A(K(spec, "discarded")))
        need(countUses(body, KS(*params[static_cast<size_t>(*d.getAsInteger())], "id")) == 1,
             "discarded formal used other than by its discard");
      const auto input = *O(spec).getInteger("input");
      if (input >= 0) {
        const auto &p = *params[static_cast<size_t>(input)];
        need(countUses(body, KS(p, "id")) == 1 && llvm::StringRef(qual(p)).ends_with("*"),
             "converted input used other than by its one conversion");
      }
      for (const auto &qrow : declarations) {
        if (!is(qrow, "effect", "descriptor_query")) continue;
        std::vector<const Value *> qdefs;
        for (const auto &d : inner(ast))
          if (is(d, "kind", "FunctionDecl") && GS(d, "name") == KS(qrow, "function")) {
            bool b = false;
            for (const auto &c2 : innerOr(d)) b = b || kindOf(c2) == "CompoundStmt";
            if (b) qdefs.push_back(&d);
          }
        const Value expectParameter = Object{{"descriptor", 0}};
        need(qdefs.size() == 1 && K(qrow, "parameter") == expectParameter, "descriptor query is not defined once");
        const auto &qfn = *qdefs[0];
        std::vector<const Value *> qparams, qbodies;
        for (const auto &c2 : inner(qfn)) {
          if (kindOf(c2) == "ParmVarDecl") qparams.push_back(&c2);
          if (kindOf(c2) == "CompoundStmt") qbodies.push_back(&c2);
        }
        if (qbodies.size() != 1) structural();
        const auto &qbody = *qbodies[0];
        auto unconst = [](std::string s) {
          size_t p;
          while ((p = s.find("const ")) != std::string::npos) s.erase(p, 6);
          return s;
        };
        need(qparams.size() == 1 && llvm::StringRef(qual(qfn)).starts_with("int (") &&
                 unconst(qual(*qparams[0])) == descriptorPointer && innerOr(qbody).size() == 1 &&
                 kindOf(innerOr(qbody)[0]) == "ReturnStmt",
             "descriptor query is not a single returned predicate");
        const auto formal = KS(*qparams[0], "id");
        std::function<bool(const Value &)> pure = [&](const Value &n) -> bool {
          const auto k = kindOf(n);
          if (k == "DeclRefExpr") return KS(K(n, "referencedDecl"), "id") == formal;
          if (k == "MemberExpr") return truthyKey(n, "isArrow") && pure(child(n));
          if (k == "BinaryOperator") {
            const auto op = KS(n, "opcode");
            if (op != "&&" && op != "||") return false;
            for (const auto &c2 : inner(n))
              if (!pure(c2)) return false;
            return true;
          }
          if (k == "UnaryOperator") return KS(n, "opcode") == "!" && pure(child(n));
          if (k == "ImplicitCastExpr" || k == "ParenExpr") {
            const auto cast = GS(n, "castKind");
            static const std::set<std::string> allowed{"LValueToRValue", "PointerToBoolean", "NoOp",
                                                       "IntegralToBoolean", "IntegralCast", "FunctionToPointerDecay"};
            return (!cast || allowed.count(*cast)) && pure(child(n));
          }
          return false;
        };
        need(pure(child(innerOr(qbody)[0])), "descriptor query is not a pure predicate of its formal");
        entry.queries.push_back({KS(qfn, "id"), KS(qrow, "function")});
        for (const auto &d : inner(ast))
          if (is(d, "kind", "FunctionDecl") && GS(d, "name") == KS(qrow, "function") && !entry.hasQuery(KS(d, "id")))
            entry.queries.push_back({KS(d, "id"), KS(qrow, "function")});
      }
      entry.spec = &spec;
      entry.typeName = typeName;
      entry.row = c.row;
      entry.members = c.members;
      entry.modeled = c.ids;
      entry.descriptor = *di;
      entry.owned = *oi;
      entry.extent = *ei;
      entry.size = containerSize(*record, typeName);
      entry.first = c.every[0][0].s;
      if (input >= 0) entry.input = KS(*params[static_cast<size_t>(input)], "id");
      for (const auto &d : A(K(spec, "discarded"))) entry.discarded.add(V(KS(*params[static_cast<size_t>(*d.getAsInteger())], "id")));
      formals = {KS(*params[static_cast<size_t>(*O(spec).getInteger("allocator"))], "id")};
    } else {
      std::vector<int64_t> ordinals;
      for (const auto &p : A(K(caller, "parameter"))) {
        auto o = O(p).getInteger("allocator");
        if (!o) structural();
        ordinals.push_back(*o);
      }
      auto sorted = ordinals;
      std::sort(sorted.begin(), sorted.end());
      std::vector<int64_t> range;
      for (size_t k = 0; k < params.size(); ++k) range.push_back(static_cast<int64_t>(k));
      bool ok = sorted == range && llvm::StringRef(qual(fn)).starts_with("int (");
      for (const auto *p : params) ok = ok && qual(*p) == descriptorPointer;
      need(ok, "caller formals are not exactly the declared descriptors");
      for (auto o : ordinals) {
        if (o < 0 || o >= static_cast<int64_t>(params.size())) structural();
        formals.push_back(KS(*params[static_cast<size_t>(o)], "id"));
      }
    }
    auto isFormal = [&](const V &d) { return d.kind == V::Str && std::count(formals.begin(), formals.end(), d.s); };

    auto literalSize = [&](const Value &start) -> int64_t {
      const auto &n = strip(start, {"IntegralCast"});
      if (kindOf(n) == "UnaryExprOrTypeTraitExpr") {
        need(is(n, "name", "sizeof") && G(n, "argType") && !G(n, "inner"), "expected sizeof with a type operand");
        const auto value = sizeofNode(n);
        need(0 < value && value < (int64_t(1) << 31), "expected positive literal size");
        const auto t = KS(K(n, "argType"), "qualType");
        bool seen = false;
        for (auto &kv : confirmed)
          if (kv.first == t) kv.second = value, seen = true;
        if (!seen) confirmed.push_back({t, value});
        return value;
      }
      need(kindOf(n) == "IntegerLiteral" && 0 < pyint(K(n, "value")) && pyint(K(n, "value")) < (int64_t(1) << 31),
           "expected positive literal size");
      return pyint(K(n, "value"));
    };
    auto callTarget = [&](const Value &n) -> std::string {
      need(kindOf(n) == "CallExpr", "expected direct call");
      const auto &in = inner(n);
      if (in.empty()) structural();
      return ref(in[0]);
    };

    std::vector<std::string> typedTags;  // insertion-ordered set
    // The lent record is bound by the contract whether or not the body names it: its
    // configured layout is checked against the container's declaration in every case.
    if (borrowing) typedTags.push_back(entry.typeName);
    VSet downcasts;
    VSet ownedFields;
    if (provider || factory) {
      ownedFields.add(entry.modeled[static_cast<size_t>(entry.owned)]);
    } else {
      std::set<std::string> bodyLocals;
      std::vector<V> found;
      std::function<void(const Value &)> scan = [&](const Value &n) {
        if (is(n, "kind", "VarDecl")) bodyLocals.insert(KS(n, "id"));
        if (is(n, "kind", "BinaryOperator") && is(n, "opcode", "=")) {
          const auto &in = inner(n);
          if (in.size() != 2) structural();
          const auto &dst = strip(in[0]);
          if (kindOf(dst) == "MemberExpr" && truthyKey(dst, "isArrow") && llvm::StringRef(qual(dst)).ends_with("*") &&
              qual(dst).find('(') == std::string::npos && qual(dst) != descriptorPointer) {
            const auto &value = strip(in[1], {"BitCast", "LValueToRValue", "NoOp"});
            bool acquired = false;
            if (kindOf(value) == "CallExpr" && !innerOr(value).empty()) {
              const auto &callee = strip(innerOr(value)[0], {"FunctionToPointerDecay"});
              const auto *rd = G(callee, "referencedDecl");
              acquired = rd && GS(*rd, "id") && acqIds.count(*GS(*rd, "id"));
            }
            if (acquired) found.push_back(V(KS(dst, "referencedMemberDecl")));
            else if (kindOf(value) == "DeclRefExpr" && is(K(value, "referencedDecl"), "kind", "VarDecl"))
              found.push_back(V{V("local?"), V(KS(dst, "referencedMemberDecl")), V(KS(K(value, "referencedDecl"), "id"))});
          }
        }
        for (const auto &c : innerOr(n)) scan(c);
      };
      scan(body);
      for (const auto &f : found) {
        if (f.isList()) {
          if (bodyLocals.count(f[2].s)) ownedFields.add(f[1]);
        } else {
          ownedFields.add(f);
        }
      }
    }

    auto layout = [&](const std::string &tag) -> Layout {
      if ((provider || factory) && tag == entry.typeName) return {entry.row, entry.members, V(), entry.modeled};
      auto l = recordLayout(tag, {descriptorPointer});
      bool any = false;
      for (const auto &f : l.fields.l) any = any || ownedFields.contains(f);
      if (any) {
        std::vector<V> members;
        for (size_t k = 0; k < l.members.l.size(); ++k) {
          V m = l.members.l[k];
          if (ownedFields.contains(l.fields.l[k]) && m[0] == V("ptr")) m.l[0] = V("own");
          members.push_back(m);
        }
        bool ok = l.row[0] == V("typed_record");
        for (size_t k = 0; k < members.size(); ++k)
          if (ownedFields.contains(l.fields.l[k])) ok = ok && members[k][0] == V("own");
        need(ok, "unsupported owned member type");
        std::vector<V> row(l.row.l.begin(), l.row.l.begin() + 5);
        for (const auto &m : members)
          row.push_back(V(m[0].s + ":" + std::to_string(m[1].i) + ":" + std::to_string(m[2].i) + ":" + std::to_string(m[3].i)));
        l.row = V::list(row);
        l.members = V::list(members);
      }
      return l;
    };

    // ---- the source paths ----
    const auto &aParam = K(acquire, "parameter");
    const auto &rParam = K(release, "parameter");
    auto argIndex = [](const Value &p, const char *key) -> size_t {
      auto i = O(p).getInteger(key);
      if (!i || *i < 0) structural();
      return static_cast<size_t>(*i);
    };
    std::vector<std::pair<std::vector<bool>, std::vector<V>>> paths;

    auto sourcePath = [&](const std::vector<bool> &choiceList) -> std::vector<V> {
      size_t cursor = 0;
      auto next = [&]() -> std::optional<bool> {
        if (cursor < choiceList.size()) return choiceList[cursor++];
        return std::nullopt;
      };
      VSet descriptors;
      for (const auto &f : formals) descriptors.add(V(f));
      VSet owners;
      VMap live;
      std::vector<V> events;
      VMap tags;
      VMap locals;
      VMap pointerAliases;
      std::vector<std::string> entryChild;
      VSet values, validated;
      if (provider && entry.pathNullable) {
        const auto rootLive = next();  // L3d: the root's alternative (null or live), chosen at entry
        if (!rootLive) throw MoreChoices{};
        live.set(V{V("receiver")}, V(*rootLive));
      } else if (provider && !entry.path.empty())
        live.set(V{V("receiver")}, V(true));
      if (provider && entry.unnamed && truthyKey(*entry.spec, "nullable") && !next())
        throw MoreChoices{};  // the premised child state of an unnamed borrowed receiver
      if (provider && entry.direct) {
        // DC1: the receiver formal is the premised entry record itself; the child state is chosen at entry.
        const V rid(entry.receiver);
        owners.add(rid);
        tags.set(rid, V(entry.typeName));
        live.set(rid, V(true));
        V token{V("child"), rid, V(entry.owned)};
        owners.add(token);
        bool ok = true;
        if (truthyKey(*entry.spec, "nullable")) {
          auto choice = next();
          if (!choice) throw MoreChoices{};
          ok = *choice;
        }
        live.set(token, V(ok));
        entryChild.push_back(entry.receiver);
        downcasts.add(rid);
      }

      std::function<std::tuple<V, int64_t, V>(const Value &)> memberOf;
      std::function<V(const Value &)> descriptorRef;
      std::function<V(const Value &)> descriptorOperand;
      memberOf = [&](const Value &start) -> std::tuple<V, int64_t, V> {
        const auto &n = strip(start);
        need(kindOf(n) == "MemberExpr" && truthyKey(n, "isArrow"), "unsupported member place");
        const V owner(ref(child(n)));
        need(owners.contains(owner) && tags.contains(owner), "member access through an untracked pointer");
        auto l = layout(tags.at(owner).s);
        if (std::find(typedTags.begin(), typedTags.end(), tags.at(owner).s) == typedTags.end())
          typedTags.push_back(tags.at(owner).s);
        const V member(KS(n, "referencedMemberDecl"));
        int64_t idx = -1;
        for (size_t k = 0; k < l.fields.l.size(); ++k)
          if (l.fields.l[k] == member && idx < 0) idx = static_cast<int64_t>(k);
        need(idx >= 0, "member of another record");
        return {owner, idx, l.members};
      };
      descriptorRef = [&](const Value &n) -> V {
        const auto &m = strip(n, {"LValueToRValue", "NoOp"});
        if (kindOf(m) == "MemberExpr" && truthyKey(m, "isArrow")) {
          auto [owner, idx, members] = memberOf(m);
          need(members[static_cast<size_t>(idx)][0] == V("desc"), "descriptor operand is not a descriptor member");
          events.push_back(V{V("dload"), owner, V(idx), V(line(m))});
          return V{V("field"), V(events.size() - 1)};
        }
        if (kindOf(m) == "DeclRefExpr" && pointerAliases.contains(V(KS(K(m, "referencedDecl"), "id"))))
          return pointerAliases.at(V(KS(K(m, "referencedDecl"), "id")));
        return descriptorOperand(n);
      };
      auto nullConstant = [&](const Value &start) -> bool {
        const Value *n = &strip(start, {"NullToPointer", "BitCast", "NoOp"});
        if (kindOf(*n) == "CStyleCastExpr" && is(*n, "castKind", "NullToPointer") && qual(*n) == "void *")
          n = &strip(child(*n));
        return kindOf(*n) == "IntegerLiteral" && pyint(K(*n, "value")) == 0;
      };
      auto pointerConstant = [&](const Value &start) -> bool {
        if (nullConstant(start)) return false;
        const auto &n = strip(start, {"BitCast", "NoOp"});
        const Value *target = nullptr;
        if (is(n, "castKind", "ArrayToPointerDecay")) {
          const auto &array = strip(child(n));
          if (kindOf(array) == "StringLiteral") return true;
          auto it = decls.find(ref(array));
          target = it == decls.end() ? nullptr : it->second;
        } else {
          need(kindOf(n) == "UnaryOperator" && KS(n, "opcode") == "&", "unsupported pointer member operand");
          auto it = decls.find(ref(child(n)));
          target = it == decls.end() ? nullptr : it->second;
        }
        need(target != nullptr && kindOf(*target) == "VarDecl", "pointer operand is not a file-scope object");
        return true;
      };
      auto scalar = [&](const Value &start) -> int64_t {
        need(qual(start) == "int", "unsupported scalar type");
        const auto &n = strip(start);
        if (kindOf(n) == "BinaryOperator" && KS(n, "opcode") == "!=") {
          const auto &in = inner(n);
          if (in.size() != 2) structural();
          for (int k = 0; k < 2; ++k) {
            const auto &load = in[static_cast<size_t>(k)];
            const auto &other = in[static_cast<size_t>(1 - k)];
            if (is(load, "castKind", "LValueToRValue") && nullConstant(other)) {
              auto [owner, idx, members] = memberOf(child(load));
              need(members[static_cast<size_t>(idx)][0] == V("ptr"), "pointer test of a non-pointer member");
              events.push_back(V{V("ptest"), owner, V(idx), V(line(n))});
              return static_cast<int64_t>(events.size() - 1);
            }
          }
          refuse("unsupported comparison");
        }
        need(is(n, "castKind", "LValueToRValue"), "unsupported scalar initializer");
        auto [owner, idx, members] = memberOf(child(n));
        need(members[static_cast<size_t>(idx)][0] != V("ptr"), "integer load of a pointer member");
        events.push_back(V{V("load"), owner, V(idx), V(line(child(n)))});
        return static_cast<int64_t>(events.size() - 1);
      };
      descriptorOperand = [&](const Value &start) -> V {
        const auto &n = strip(start, {"LValueToRValue"});
        if (kindOf(n) == "UnaryOperator" && KS(n, "opcode") == "&") {
          const V d(ref(child(n)));
          need(descriptors.contains(d) && !isFormal(d) && qual(child(n)) == descriptorType,
               "descriptor operand is not a local descriptor");
          return d;
        }
        const V d(ref(n));
        need(isFormal(d), "descriptor operand is not a declared formal");
        return d;
      };
      auto descriptorValue = [&](const Value &start) -> V {
        const auto &n = strip(start, {"LValueToRValue"});
        if (kindOf(n) == "UnaryOperator" && KS(n, "opcode") == "*") {
          const V d(ref(child(n)));
          return isFormal(d) ? d : V();
        }
        if (kindOf(n) == "DeclRefExpr") {
          const V id(KS(K(n, "referencedDecl"), "id"));
          if (descriptors.contains(id) && !isFormal(id)) return id;
        }
        return V();
      };
      std::function<void(const Value &)> inert = [&](const Value &n) {
        const auto k = kindOf(n);
        need((k != "CallExpr" && k != "BinaryOperator" && k != "CompoundAssignOperator") ||
                 (k == "BinaryOperator" && KS(n, "opcode") != "="),
             "effectful descriptor operand");
        need(k != "UnaryOperator" || (KS(n, "opcode") != "++" && KS(n, "opcode") != "--"), "effectful descriptor operand");
        if (k == "DeclRefExpr")
          need(!owners.contains(V(KS(K(n, "referencedDecl"), "id"))), "descriptor write exposes a tracked pointer");
        for (const auto &c : innerOr(n)) inert(c);
      };
      auto aliases = [&](const V &d, int64_t site) {
        if (isFormal(d)) {
          for (const auto &other : formals)
            if (V(other) != d) events.push_back(V{V("invalidate"), V(other), V(site)});
          for (const auto &f : formals) validated.discard(V(f));
        }
      };
      auto owned = [&](const Value &n) -> V {
        const auto &m = strip(n, {"LValueToRValue", "NoOp", "BitCast"});
        if (kindOf(m) != "MemberExpr" || !truthyKey(m, "isArrow")) return V();
        auto [owner, idx, members] = memberOf(m);
        if (members[static_cast<size_t>(idx)][0] != V("own")) return V();
        V token{V("child"), owner, V(idx)};
        owners.add(token);
        return token;
      };
      auto valueOf = [&](const Value &n) -> V {
        need(qual(n) == "size_t", "scalar operand is not size_t");
        const auto &m = strip(n, {"LValueToRValue"});
        if (kindOf(m) == "DeclRefExpr" && values.contains(V(KS(K(m, "referencedDecl"), "id"))))
          return V{V("v"), V(KS(K(m, "referencedDecl"), "id"))};
        const auto &c = strip(n, {"IntegralCast"});
        need(kindOf(c) == "IntegerLiteral" && pyint(K(c, "value")) >= 0, "unsupported scalar operand");
        return V{V("c"), pyintJ(K(c, "value"))};
      };
      // M2c: a record provider's size_t operand (allocator_correspondence.pvalue).
      std::map<std::string, std::string> valueAliases;  // size_t local initialized by checked arithmetic -> result node
      // An M2c operand-expression site whose first token comes from a macro: the expansion line, when
      // the expansion lies inside the analysed definition (allocator_correspondence.site_line).
      auto siteLine = [&](const Value &n) -> int64_t {
        const auto &pos = K(K(n, "range"), "begin");
        if (!G(pos, "spellingLoc") && !G(pos, "expansionLoc")) return line(n);
        const Value *e = G(pos, "expansionLoc");
        const auto offset = e ? O(*e).getInteger("offset") : std::nullopt;
        const auto lo = O(begin).getInteger("offset"), hi = O(end).getInteger("offset");
        need(offset && !G(*e, "includedFrom") && lo && hi && *lo <= *offset && *offset <= *hi,
             "unsupported macro evaluation site");
        const size_t at = std::min(static_cast<size_t>(*offset), data.size());
        return static_cast<int64_t>(std::count(data.begin(), data.begin() + static_cast<long>(at), '\n')) + 1;
      };
      // size_t compatibility by canonical type identity, not by spelling (allocator_correspondence.sized):
      // the configured canonical type of size_t comes from the translation unit's `typedef ... size_t`
      // declarations, the declared `size` formals and every body node written as size_t, which must
      // agree on exactly one canonical type; an operand is a size_t exactly when its canonical type
      // (its desugared type when sugared, else its written type) is that one.
      auto canonical = [&](const Value *t) -> std::optional<std::string> {
        if (!t) return std::nullopt;
        if (const auto d = GS(*t, "desugaredQualType")) return d;
        return GS(*t, "qualType");
      };
      std::set<std::optional<std::string>> sizeCanonical;
      for (const auto &d : inner(ast))
        if (GS(d, "kind") == std::optional<std::string>("TypedefDecl") &&
            GS(d, "name") == std::optional<std::string>("size_t"))
          sizeCanonical.insert(canonical(G(d, "type")));
      if (provider)
        for (const auto &[ordinal, decl] : entry.sizeInputs)
          if (ordinal >= 0 && static_cast<size_t>(ordinal) < params.size())
            sizeCanonical.insert(canonical(G(*params[static_cast<size_t>(ordinal)], "type")));
      std::function<void(const Value &)> spellings = [&](const Value &x) {
        if (const auto *t = G(x, "type"))
          if (GS(*t, "qualType") == std::optional<std::string>("size_t")) sizeCanonical.insert(canonical(t));
        if (G(x, "inner"))
          for (const auto &y : inner(x)) spellings(y);
      };
      spellings(body);
      const std::optional<std::string> sizeType =
          sizeCanonical.size() == 1 ? *sizeCanonical.begin() : std::optional<std::string>();
      auto sized = [&](const Value &x) { return sizeType.has_value() && canonical(G(x, "type")) == sizeType; };
      // M2d: lowering's providerAssignOperand (allocator_correspondence.assign_event).
      auto assignEvent = [&](const V &target, const V &operand_, const V &site) {
        if (operand_[0] == V("v")) {
          if (!(operand_[1] == target)) events.push_back(V{V("vset"), target, operand_, site});
        } else {
          events.push_back(V{V("arith"), V("add"), operand_, V{V("c"), V(0)}, target, site});
        }
      };
      auto sizeFormal = [&](const std::string &d) {
        return provider && entry.inputKind.count(d) && entry.inputKind.at(d) == "size"; };
      // A size_t constant operand's value and whether it is positive (allocator_correspondence.pconstant).
      auto pconstant = [&](const Value &n) -> std::optional<std::pair<V, bool>> {
        if (!sized(n)) return std::nullopt;
        const auto &c = strip(n, {"IntegralCast"});
        if (kindOf(c) != "IntegerLiteral" || pyint(K(c, "value")) < 0) return std::nullopt;
        const auto text = KS(c, "value");
        return std::make_pair(pyintJ(K(c, "value")), text.find_first_not_of('0') != std::string::npos);
      };
      bool macroSites = false;  // M5: a copy's operands lie in a macro's arguments (their expansion line)
      std::function<V(const Value &)> pvalue = [&](const Value &n) -> V {
        need(sized(n), "scalar operand is not size_t");
        const auto &m = strip(n, {"LValueToRValue"});
        if (kindOf(m) == "DeclRefExpr") {
          std::string d = KS(K(m, "referencedDecl"), "id");
          if (valueAliases.count(d)) d = valueAliases.at(d);
          need(values.contains(V(d)) || sizeFormal(d), "unsupported scalar comparison operand");
          return V{V("v"), V(d)};
        }
        if (kindOf(m) == "MemberExpr" && &m != &n) {
          auto [owner, idx, members] = memberOf(m);
          need(std::find(entry.scalarMembers.begin(), entry.scalarMembers.end(), idx) != entry.scalarMembers.end() &&
                   tags.contains(owner) && tags.at(owner) == V(entry.typeName),
               "unsupported scalar comparison operand");
          events.push_back(V{V("vload"), owner, V(idx), V(KS(n, "id")), V(macroSites ? siteLine(m) : line(m))});
          return V{V("v"), V(KS(n, "id"))};
        }
        if (kindOf(m) == "BinaryOperator" && (KS(m, "opcode") == "+" || KS(m, "opcode") == "-")) {
          const auto &args = inner(m);
          if (args.size() < 2) structural();
          const V left = pvalue(args[0]);
          const V right = pvalue(args[1]);
          events.push_back(V{V("arith"), V(KS(m, "opcode") == "+" ? "add" : "sub"), left, right, V(KS(m, "id")),
                             V(siteLine(m))});
          return V{V("v"), V(KS(m, "id"))};
        }
        if (kindOf(m) == "BinaryOperator" && (KS(m, "opcode") == "*" || KS(m, "opcode") == "/")) {
          // M2d: `a * K`, `K * a` and `a / K` (allocator_correspondence.pvalue).
          const auto &args = inner(m);
          if (args.size() < 2) structural();
          const bool mul = KS(m, "opcode") == "*";
          auto k = pconstant(args[1]);
          const Value *other = &args[0];
          if (mul && !k) {
            k = pconstant(args[0]);
            other = &args[1];
          }
          need(k.has_value() && k->second, "unsupported scalar comparison operand");
          const V operand_ = pvalue(*other);
          events.push_back(V{V("arith"), V(mul ? "mul" : "div"), operand_, V{V("c"), k->first}, V(KS(m, "id")),
                             V(siteLine(m))});
          return V{V("v"), V(KS(m, "id"))};
        }
        const auto &c = strip(n, {"IntegralCast"});
        need(kindOf(c) == "IntegerLiteral" && pyint(K(c, "value")) >= 0, "unsupported scalar comparison operand");
        return V{V("c"), pyintJ(K(c, "value"))};
      };
      static const std::map<std::string, std::string> comparisons{{">", "gt"}, {">=", "ge"}, {"<", "lt"},
                                                                  {"<=", "le"}, {"==", "eq"}, {"!=", "ne"}};
      std::function<std::optional<bool>(const Value &)> condition = [&](const Value &t) -> std::optional<bool> {
        const auto &t0 = strip(t);
        const bool neg = kindOf(t0) == "UnaryOperator" && KS(t0, "opcode") == "!";
        const auto &in = neg ? strip(child(t0)) : t0;
        if (kindOf(in) == "CallExpr") {
          const auto &args = inner(in);
          if (args.empty()) structural();
          const auto &callee = strip(args[0], {"FunctionToPointerDecay"});
          const auto *rd = G(callee, "referencedDecl");
          const auto id = rd ? GS(*rd, "id") : std::nullopt;
          if (!id || !entry.hasQuery(*id)) return std::nullopt;
          need(args.size() == 2, "descriptor query arity");
          const V d = descriptorOperand(strip(args[1], {"NoOp"}));
          auto ok = next();
          if (!ok) throw MoreChoices{};
          events.push_back(V{V("query"), d, V(line(in))});
          if (*ok) validated.add(d);
          return *ok != neg;
        }
        if (kindOf(in) == "BinaryOperator" && KS(in, "opcode") == "&&" && !neg) {
          const auto &args = inner(in);
          if (args.size() < 2) structural();
          auto left = condition(args[0]);
          need(left.has_value(), "unsupported conjunction operand");
          if (!*left) return false;
          auto right = condition(args[1]);
          need(right.has_value(), "unsupported conjunction operand");
          return *right;
        }
        if (kindOf(in) == "BinaryOperator" && comparisons.count(KS(in, "opcode"))) {
          const auto &args = inner(in);
          std::vector<V> operands;
          if (provider) {
            bool all = true;
            for (const auto &x : args) all = all && sized(x);
            need(all, "unsupported scalar condition operands");
            for (const auto &x : args) operands.push_back(pvalue(x));
          } else
            for (const auto &x : args) operands.push_back(valueOf(x));
          if (operands.size() != 2) structural();
          auto ok = next();
          if (!ok) throw MoreChoices{};
          events.push_back(V{V("compare"), V(comparisons.at(KS(in, "opcode"))), operands[0], operands[1],
                             V(provider ? siteLine(in) : line(in))});
          return *ok != neg;
        }
        return std::nullopt;
      };
      auto acquisition = [&](const V &var, const Value &call, const V &dest) {
        need(acqIds.count(callTarget(call)) && inner(call).size() == 3, "expected declared acquisition");
        const auto &args = inner(call);
        const auto &descArg = args[1 + argIndex(aParam, "descriptor")];
        const V d = descriptorRef(descArg);
        need(!factory || entry.queries.empty() || validated.contains(d),
             "acquisition not preceded by the declared descriptor query");
        const auto &sizeArg = args[1 + argIndex(aParam, "size")];
        const auto &sized = strip(sizeArg, {"LValueToRValue"});
        V size;
        if (factory && kindOf(sized) == "DeclRefExpr" && values.contains(V(KS(K(sized, "referencedDecl"), "id"))))
          size = V{V("v"), V(KS(K(sized, "referencedDecl"), "id"))};
        else
          size = V(literalSize(sizeArg));
        owners.add(var);
        auto ok = next();
        if (!ok) throw MoreChoices{};
        live.set(var, V(*ok));
        for (auto &kv : live.items)
          if (kv.first.isList() && kv.first.size() >= 2 && kv.first[1] == var) kv.second = V(false);
        events.push_back(V{V("acquire"), var, d, size, V(line(call)), dest});
      };
      // M3: the resize result whose null test must be the next statement.
      V shape;
      auto resize = [&](const V &var, const Value &call) {
        need(borrowing && entry.arith && GS(*entry.spec, "mode") == std::optional<std::string>("exclusive") &&
                 inner(call).size() == 5,
             "resize outside an exclusive receiver with path arithmetic");
        const auto &args = inner(call);
        const V d = descriptorRef(args[1 + argIndex(*zParam, "descriptor")]);
        const V token = owned(args[1 + argIndex(*zParam, "base")]);
        need(!token.isNull() && std::count(entryChild.begin(), entryChild.end(), token[1].s),
             "resize base is not the receiver's owned member");
        const V old = pvalue(args[1 + argIndex(*zParam, "old_size")]);
        const V nu = pvalue(args[1 + argIndex(*zParam, "new_size")]);
        need(old[0] == V("v") && nu[0] == V("v"), "resize extents must be size_t values");
        owners.add(var);
        auto ok = next();
        if (!ok) throw MoreChoices{};
        live.set(var, V(*ok));
        if (*ok) live.set(token, V(false));
        events.push_back(V{V("resize"), var, d, token, old, nu, V(line(call))});
        shape = var;
      };

      // L3c (allocator_correspondence.dispatch_test): `R->f(R, …) OP K`, or its negation, K an int literal.
      struct DispatchTest {
        const Value *call, *cmp;
        const std::tuple<std::string, int64_t, int64_t> *slot;
        std::string op;
        int64_t value;
        bool neg;
        std::optional<int64_t> direct = std::nullopt;  // M1: a direct call's target id (no slot)
      };
      auto dispatchTest = [&](const Value &t) -> std::optional<DispatchTest> {
        const auto &t0 = strip(t);
        const bool neg = kindOf(t0) == "UnaryOperator" && KS(t0, "opcode") == "!";
        const auto &cmp = neg ? strip(child(t0)) : t0;
        if (kindOf(cmp) != "BinaryOperator" || !comparisons.count(KS(cmp, "opcode"))) return std::nullopt;
        const auto &operands = inner(cmp);
        if (operands.size() != 2) structural();
        const auto &call = strip(operands[0]);
        const auto *slot = dispatchCall(call);
        std::optional<int64_t> direct;
        if (!slot) {
          direct = directCall(call);  // M1
          if (!direct) return std::nullopt;
        }
        const auto &rhs = strip(operands[1]);
        const bool minus = kindOf(rhs) == "UnaryOperator" && KS(rhs, "opcode") == "-";
        const auto &literal = minus ? strip(child(rhs)) : rhs;
        need(qual(call) == "int" && kindOf(literal) == "IntegerLiteral",
             "unsupported dispatch result use: an int result compared with an int literal");
        const int64_t k = pyint(K(literal, "value"));
        return DispatchTest{&call, &cmp, slot, comparisons.at(KS(cmp, "opcode")), minus ? -k : k, neg, direct};
      };
      // The slot's configured offset, its provider, the arguments after the receiver (a byte-source formal
      // by ordinal, or a size_t value), the result test, the site.
      auto dispatchEvent = [&](const Value &call, const std::tuple<std::string, int64_t, int64_t> *slot, V test,
                               int64_t at, std::optional<int64_t> direct = std::nullopt) {
        std::vector<V> args;
        const auto &in = inner(call);
        for (size_t i = 2; i < in.size(); ++i) {
          const auto &d = strip(in[i], {"LValueToRValue"});
          std::optional<int64_t> ordinal;
          if (const auto *list = O(*entry.spec).getArray("inputs"))
            for (const auto &x : *list)
              if (!ordinal && is(x, "kind", "byte_source") && kindOf(d) == "DeclRefExpr" && G(d, "referencedDecl") &&
                  KS(*params[static_cast<size_t>(*K(x, "parameter").getAsInteger())], "id") ==
                      GS(K(d, "referencedDecl"), "id"))
                ordinal = *K(x, "parameter").getAsInteger();
          if (ordinal) {
            args.push_back(V{V("s"), V(*ordinal)});
            continue;
          }
          need(entry.arith, "unsupported dispatch argument: a byte-source formal or a size_t value");
          macroSites = true;
          const V value = pvalue(in[i]);
          macroSites = false;
          need(value[0] == V("v"), "unsupported dispatch argument: a byte-source formal or a size_t value");
          args.push_back(value);
        }
        if (direct)  // M1: a direct call's event (no slot); M1.2: the pin's nullable-entry flag
          events.push_back(V{V("call"), V(*direct), V::list(args), test, V(at), V(nullableCallIds.count(*direct) > 0)});
        else
          events.push_back(V{V("dispatch"), V(std::get<1>(*slot)), V(std::get<2>(*slot)), V::list(args), test, V(at)});
      };
      std::function<bool(const Value &)> visit = [&](const Value &n) -> bool {
        const auto k = kindOf(n);
        if (k == "CompoundStmt") {
          for (const auto &c : innerOr(n)) {
            if (!shape.isNull()) {
              need(failureShape(c, shape), "a resize result must be tested by the next statement");
              shape = V();
            }
            if (visit(c)) return true;
          }
          if (!shape.isNull()) need(false, "a resize result must be tested by the next statement");
          return false;
        }
        if (provider && k == "CStyleCastExpr" && is(n, "castKind", "ToVoid") && !inner(n).empty()) {
          // S1-A: `(void)g(…)`: a direct call of a declared callee, its result discarded (the call event)
          const Value *call = &inner(n)[0];
          while (is(*call, "kind", "ParenExpr")) call = &innerOr(*call)[0];
          if (is(*call, "kind", "CallExpr"))
            if (const auto direct = directCall(*call)) {
              dispatchEvent(*call, nullptr, V(), siteLine(*call), direct);
              return false;
            }
        }
        if (borrowing && k == "CStyleCastExpr" && is(n, "castKind", "ToVoid") && ref(child(n)) == entry.receiver)
          return false;  // a discarded borrowed receiver: no operation
        if (provider && !entry.inputs.empty() && k == "CStyleCastExpr" && is(n, "castKind", "ToVoid") &&
            entry.inputs.count(ref(child(n))))
          return false;  // a discarded provider formal: no operation
        if (factory && k == "CStyleCastExpr" && is(n, "castKind", "ToVoid")) {
          need(entry.discarded.contains(V(ref(child(n)))), "discard of an undeclared formal");
          return false;
        }
        if (provider && k == "CallExpr") {
          if (const auto *slot = dispatchCall(n)) {
            dispatchEvent(n, slot, V(), siteLine(n));
            return false;
          }
          if (const auto direct = directCall(n)) {  // M1: a direct call of a declared callee
            dispatchEvent(n, nullptr, V(), siteLine(n), direct);
            return false;
          }
        }
        if (provider && k == "IfStmt" && !inner(n).empty() && unmodelled(inner(n)[0])) {
          // S2: an unmodelled condition: one nondeterministic choice (the graph's two-target `edges`).
          const auto &in = inner(n);
          if (in.size() < 2) structural();
          auto ok = next();
          if (!ok) throw MoreChoices{};
          events.push_back(V{V("choose")});
          if (*ok) return visit(in[1]);
          for (size_t j = 2; j < in.size(); ++j)
            if (visit(in[j])) return true;
          return false;
        }
        if (provider && k == "IfStmt") {
          const auto &in = inner(n);
          if (in.size() < 2) structural();
          if (auto dt = dispatchTest(in[0])) {
            dispatchEvent(*dt->call, dt->slot, V{V(dt->op), V(dt->value)}, siteLine(*dt->cmp), dt->direct);
            auto ok = next();
            if (!ok) throw MoreChoices{};
            if (*ok != dt->neg) return visit(in[1]);
            for (size_t j = 2; j < in.size(); ++j)
              if (visit(in[j])) return true;
            return false;
          }
        }
        if ((factory || (provider && entry.arith)) && k == "IfStmt") {
          const auto &in = inner(n);
          if (in.size() < 2) structural();
          auto outcome = condition(in[0]);
          if (outcome) {
            if (*outcome) return visit(in[1]);
            for (size_t j = 2; j < in.size(); ++j)
              if (visit(in[j])) return true;
            return false;
          }
        }
        if (factory && k == "ReturnStmt") {
          const auto &value = child(n);
          if (nullConstant(value)) {
            events.push_back(V{V("export_null"), V(line(n))});
            return true;
          }
          const auto &address = strip(value);
          need(kindOf(address) == "UnaryOperator" && KS(address, "opcode") == "&", "unsupported factory result");
          const auto &m = strip(child(address));
          need(kindOf(m) == "MemberExpr" && truthyKey(m, "isArrow") && KS(m, "referencedMemberDecl") == entry.first,
               "result is not the container's first member");
          const V owner(ref(child(m)));
          need(owners.contains(owner) && tags.contains(owner) && tags.at(owner) == V(entry.typeName),
               "result is not the constructed record");
          events.push_back(V{V("export"), owner, V(line(n))});
          return true;
        }
        if (k == "DeclStmt") {
          const auto &v = child(n);
          if (provider && !entry.path.empty() && GS(v, "id") && entry.pathLocals.count(*GS(v, "id")))
            return false;  // L3d: a path local names a path prefix's value: no operation
          if (provider && entry.arith && kindOf(v) == "VarDecl" && !truthyKey(v, "storageClass") && !G(v, "init") &&
              sized(v)) {
            // M2d: `size_t x;` an unassigned local (a read before assignment is CR001).
            values.add(V(KS(v, "id")));
            return false;
          }
          need(kindOf(v) == "VarDecl" && !truthyKey(v, "storageClass") && G(v, "init"), "unsupported automatic declaration");
          const auto &init = child(v);
          const V vid(KS(v, "id"));
          if (provider && entry.arith && sized(v) && kindOf(strip(init)) == "BinaryOperator" &&
              (KS(strip(init), "opcode") == "+" || KS(strip(init), "opcode") == "-" || KS(strip(init), "opcode") == "*" ||
               KS(strip(init), "opcode") == "/")) {
            // M2c/M2d: `size_t x = a + b;` (or -, *, /) names the checked result.
            const V result = pvalue(init);
            valueAliases[vid.s] = result[1].s;
            values.add(result[1]);
            return false;
          }
          if (provider && entry.arith && qual(v) == "size_t") {
            // M2b: `size_t x = r->m;` names m's entry symbol (the engines check the claim).
            const auto &load = strip(init);
            if (!(is(load, "castKind", "LValueToRValue") && kindOf(strip(child(load))) == "MemberExpr")) {
              // M2d: another provider value initializes x's own local.
              const V operand_ = pvalue(init);
              values.add(vid);
              assignEvent(vid, operand_, V(line(v)));
              return false;
            }
            auto [owner, idx, members] = memberOf(child(load));
            need(std::find(entry.scalarMembers.begin(), entry.scalarMembers.end(), idx) != entry.scalarMembers.end() &&
                     tags.contains(owner) && tags.at(owner) == V(entry.typeName),
                 "unsupported size_t local initializer");
            values.add(vid);
            events.push_back(V{V("vload"), owner, V(idx), vid, V(line(v))});
            return false;
          }
          if (factory && qual(v) == "size_t") {
            const auto &cast = strip(init);
            values.add(vid);
            if (kindOf(cast) == "CStyleCastExpr" && is(cast, "castKind", "PointerToIntegral")) {
              need(qual(cast) == "size_t" && entry.input && ref(child(cast)) == *entry.input, "unsupported converted input");
              events.push_back(V{V("input"), vid, V(line(v))});
            } else {
              values.discard(vid);
              const V operand_ = valueOf(init);
              values.add(vid);
              events.push_back(V{V("vset"), vid, operand_, V(line(v))});
            }
            return false;
          }
          if (factory && qual(v) == entry.typeName + " *") tags.set(vid, V(entry.typeName));
          if (qual(v) == descriptorType) {
            descriptors.add(vid);
            const V src = descriptorValue(init);
            if (!src.isNull() && copyPreserves) {
              events.push_back(V{V("copy"), src, vid, V(line(v))});
            } else {
              inert(init);
              events.push_back(V{V("invalidate"), vid, V(line(v))});
            }
            return false;
          }
          if (qual(v) == "int") {
            locals.set(vid, V(scalar(init)));
            return false;
          }
          if (qual(v) == descriptorPointer) {
            pointerAliases.set(vid, descriptorRef(init));
            return false;
          }
          const auto &cast = strip(init);
          if (provider && kindOf(cast) == "CStyleCastExpr") {
            need(tags.size() == 0 && is(cast, "castKind", "BitCast") && qual(v) == entry.typeName + " *" &&
                     qual(cast) == qual(v) && ref(child(cast)) == entry.receiver,
                 "unsupported consumed receiver downcast");
            owners.add(vid);
            tags.set(vid, V(entry.typeName));
            live.set(vid, V(true));
            V token{V("child"), vid, V(entry.owned)};
            owners.add(token);
            bool ok = true;
            if (truthyKey(*entry.spec, "nullable")) {
              auto choice = next();
              if (!choice) throw MoreChoices{};
              ok = *choice;
            }
            live.set(token, V(ok));
            entryChild.push_back(vid.s);
            downcasts.add(vid);
            return false;
          }
          const V token = owned(init);
          if (!token.isNull()) {
            need(llvm::StringRef(qual(v)).ends_with("*") && !llvm::StringRef(qual(v)).starts_with("const"),
                 "unsupported extraction");
            owners.add(vid);
            const auto *was = live.find(token);
            live.set(vid, was ? *was : V(false));
            live.set(token, V(false));
            events.push_back(V{V("move"), token, vid, V(line(v))});
            return false;
          }
          const auto &call = strip(init, {"BitCast"});
          need(llvm::StringRef(qual(v)).ends_with("*") && !llvm::StringRef(qual(v)).starts_with("const") &&
                   kindOf(call) == "CallExpr",
               "unsupported local declaration");
          if (resizeTarget(call)) {
            resize(vid, call);
            return false;
          }
          static const std::regex tagged(R"(struct [A-Za-z_]\w* \*)");
          if (std::regex_match(qual(v), tagged)) tags.set(vid, V(qual(v).substr(0, qual(v).size() - 2)));
          acquisition(vid, call, V());
          return false;
        }
        if (k == "CompoundAssignOperator" && provider && entry.arith) {
          // M4: `r->m += e;` (allocator_correspondence: lowering's compoundAdd).
          need(KS(n, "opcode") == "+=", "unsupported compound assignment operator");
          const auto &args = inner(n);
          if (args.size() < 2) structural();
          const auto &dst = strip(args[0], {});
          const auto &rhs = args[1];
          need(kindOf(dst) == "MemberExpr" && truthyKey(dst, "isArrow") &&
                   kindOf(strip(child(dst), {"LValueToRValue"})) == "DeclRefExpr" && owners.contains(V(ref(child(dst)))),
               "unsupported compound assignment");
          auto [owner, idx, members_] = memberOf(dst);
          need(std::find(entry.scalarMembers.begin(), entry.scalarMembers.end(), idx) != entry.scalarMembers.end() &&
                   tags.contains(owner) && tags.at(owner) == V(entry.typeName) && sized(dst) &&
                   canonical(G(n, "computeLHSType")) == sizeType && canonical(G(n, "computeResultType")) == sizeType,
               "unsupported compound assignment");
          const Value *written = &rhs;
          while (kindOf(*written) == "ParenExpr" || kindOf(*written) == "ImplicitCastExpr") written = &child(*written);
          need(sized(rhs) && (sized(*written) || kindOf(*written) == "IntegerLiteral"),
               "compound assignment operand is not a size_t value");
          events.push_back(V{V("vload"), owner, V(idx), V(KS(dst, "id")), V(line(dst))});
          const V right = pvalue(rhs);
          events.push_back(V{V("arith"), V("add"), V{V("v"), V(KS(dst, "id"))}, right, V(KS(n, "id")), V(siteLine(n))});
          events.push_back(V{V("vstore"), owner, V(idx), V(KS(n, "id")), V(line(n))});
          return false;
        }
        if (k == "BinaryOperator") {
          need(KS(n, "opcode") == "=", "unsupported assignment");
          const auto &in = inner(n);
          if (in.size() != 2) structural();
          if (provider && !entry.memberWrites.empty() && declaredWrite(in[0])) {
            // E2: a declared write of an integer member of a path object, disjoint from the path's storage
            // (checked from the configured layout): a literal or a value formal; no event.
            const auto &v = writeValue(in[1]);
            need(kindOf(v) == "IntegerLiteral" ||
                     (kindOf(v) == "DeclRefExpr" && G(v, "referencedDecl") &&
                      entry.valueFormals.count(KS(K(v, "referencedDecl"), "id"))),
                 "unsupported member write value");
            return false;
          }
          const auto &dst = strip(in[0]);
          const auto &rhs = in[1];
          if (factory && kindOf(dst) == "DeclRefExpr" && values.contains(V(KS(K(dst, "referencedDecl"), "id")))) {
            const V value = valueOf(rhs);
            events.push_back(V{V("vset"), V(KS(K(dst, "referencedDecl"), "id")), value, V(line(dst))});
            return false;
          }
          if (provider && entry.arith && kindOf(dst) == "DeclRefExpr" &&
              GS(K(dst, "referencedDecl"), "kind") == std::optional<std::string>("VarDecl")) {
            std::string d = KS(K(dst, "referencedDecl"), "id");
            if (valueAliases.count(d)) d = valueAliases.at(d);
            if (values.contains(V(d))) {
              // M2d: `x = value;` reassigns a size_t local.
              const V operand_ = pvalue(rhs);
              assignEvent(V(d), operand_, V(line(dst)));
              return false;
            }
          }
          if (factory && kindOf(dst) == "MemberExpr" && !truthyKey(dst, "isArrow")) {
            const auto &outer = strip(child(dst));
            need(kindOf(outer) == "MemberExpr" && truthyKey(outer, "isArrow"), "unsupported nested member place");
            const V owner(ref(child(outer)));
            need(owners.contains(owner) && tags.contains(owner), "member access through an untracked pointer");
            auto l = layout(tags.at(owner).s);
            if (std::find(typedTags.begin(), typedTags.end(), tags.at(owner).s) == typedTags.end())
              typedTags.push_back(tags.at(owner).s);
            const V key{V(KS(outer, "referencedMemberDecl")), V(KS(dst, "referencedMemberDecl"))};
            int64_t at = -1;
            for (size_t j = 0; j < l.fields.l.size(); ++j)
              if (l.fields.l[j] == key && at < 0) at = static_cast<int64_t>(j);
            need(at >= 0 && l.members[static_cast<size_t>(at)][0] == V("fn"), "unsupported nested member");
            const auto &target = strip(rhs, {"FunctionToPointerDecay"});
            need(kindOf(target) == "DeclRefExpr" && is(K(target, "referencedDecl"), "kind", "FunctionDecl") &&
                     qual(strip(rhs)) == qual(dst),
                 "function member store of another operand");
            events.push_back(V{V("fstore"), owner, V(at), V(KS(K(target, "referencedDecl"), "name")), V(line(dst))});
            return false;
          }
          if (kindOf(dst) == "DeclRefExpr" && owners.contains(V(KS(K(dst, "referencedDecl"), "id")))) {
            acquisition(V(KS(K(dst, "referencedDecl"), "id")), strip(rhs, {"BitCast"}), V());
            return false;
          }
          if (kindOf(dst) == "MemberExpr" && truthyKey(dst, "isArrow") && owners.contains(V(ref(child(dst))))) {
            auto [owner, idx, members] = memberOf(dst);
            const auto kind = members[static_cast<size_t>(idx)][0].s;
            if (kind == "own") {
              const V token = owned(dst);
              const auto &value = strip(rhs, {"BitCast"});
              if (kindOf(value) == "CallExpr") {
                acquisition(token, value, V{owner, V(idx)});
              } else if (nullConstant(rhs)) {
                live.set(token, V(false));
                events.push_back(V{V("setnull"), token, V(line(dst))});
              } else {
                const V local(ref(rhs));
                need(owners.contains(local) && live.contains(local) && !tags.contains(local),
                     "unsupported owned member operand");
                live.set(token, live.at(local));
                live.set(local, V(false));
                events.push_back(V{V("move"), local, token, V(line(dst))});
              }
              return false;
            }
            if (kind == "desc") {
              const V d = descriptorRef(rhs);
              events.push_back(V{V("dstore"), owner, V(idx), d, V(line(dst))});
              return false;
            }
            if (kind == "ptr") {
              const bool constant = pointerConstant(rhs);
              events.push_back(V{V("pstore"), owner, V(idx), V(constant), V(line(dst))});
              return false;
            }
            if ((factory || (provider && !entry.scalarMembers.empty())) &&
                (kind == "uint" || kind == "ulong" || kind == "ullong")) {
              const auto &m = strip(rhs, {"LValueToRValue"});
              if (kindOf(m) == "DeclRefExpr") {
                std::string d = KS(K(m, "referencedDecl"), "id");
                if (valueAliases.count(d)) d = valueAliases.at(d);
                if (values.contains(V(d)) || sizeFormal(d)) {
                  need(qual(rhs) == "size_t", "value store of another type");
                  events.push_back(V{V("vstore"), owner, V(idx), V(d), V(line(dst))});
                  return false;
                }
              }
            }
            const auto &value = kind != "int" ? strip(rhs, {"IntegralCast"}) : strip(rhs);
            need(kindOf(value) == "IntegerLiteral" && qual(value) == "int", "unsupported member store operand");
            events.push_back(V{V("store"), owner, V(idx), pyintJ(K(value, "value")), V(line(dst))});
            return false;
          }
          if (kindOf(dst) == "MemberExpr") {
            const auto &base = strip(child(dst), {"LValueToRValue"});
            const V d(ref(base));
            const bool arrow = truthyKey(dst, "isArrow");
            need((arrow && isFormal(d)) || (!arrow && descriptors.contains(d) && !isFormal(d)),
                 "unsupported descriptor member place");
            inert(rhs);
            events.push_back(V{V("invalidate"), d, V(line(dst))});
            validated.discard(d);
            aliases(d, line(dst));
            return false;
          }
          V d;
          if (kindOf(dst) == "UnaryOperator" && KS(dst, "opcode") == "*") {
            d = V(ref(child(dst)));
            need(isFormal(d), "unsupported descriptor place");
          } else {
            d = V(ref(dst));
            need(descriptors.contains(d) && !isFormal(d), "unsupported assignment destination");
          }
          const V src = descriptorValue(rhs);
          if (!src.isNull() && src != d && copyPreserves) {
            events.push_back(V{V("copy"), src, d, V(line(dst))});
          } else {
            inert(rhs);
            events.push_back(V{V("invalidate"), d, V(line(dst))});
            validated.discard(d);
          }
          aliases(d, line(dst));
          return false;
        }
        if (k == "CallExpr" && provider && copyCall(n)) {
          // M5: memcpy(r->m + OFF, src, N) (allocator_correspondence).
          need(entry.arith, "unsupported copy: no path facts");
          const auto &in = inner(n);
          const auto &dst = strip(in[1], {"BitCast"});
          const auto &dstIn = innerOr(dst);
          need(kindOf(dst) == "BinaryOperator" && KS(dst, "opcode") == "+" && dstIn.size() == 2 &&
                   (qual(dstIn[0]) == "char *" || qual(dstIn[0]) == "signed char *" || qual(dstIn[0]) == "unsigned char *"),
               "unsupported copy destination");
          const V token = owned(dstIn[0]);
          need(!token.isNull(), "a copy destination must be the receiver's owned member");
          const auto &source = strip(in[2], {"BitCast", "LValueToRValue", "NoOp"});
          const auto found = kindOf(source) == "DeclRefExpr" ? entry.regionSources.find(KS(K(source, "referencedDecl"), "id"))
                                                             : entry.regionSources.end();
          need(found != entry.regionSources.end(), "a copy source must be a byte-source formal with a declared region");
          macroSites = true;
          const V off = pvalue(dstIn[1]);
          const V count = pvalue(in[3]);
          macroSites = false;
          need(off[0] == V("v") && count[0] == V("v"), "unsupported copy operand");
          events.push_back(V{V("arith"), V("add"), off, count, V(KS(n, "id")), V(siteLine(n))});
          events.push_back(V{V("bytecopy"), token, off, count, V(KS(n, "id")), V(found->second), V(siteLine(n))});
          return false;
        }
        if (k == "CallExpr") {
          need(relIds.count(callTarget(n)) && inner(n).size() == 4, "unaccounted call");
          const auto &args = inner(n);
          const V d = descriptorRef(args[1 + argIndex(rParam, "descriptor")]);
          const auto &sizeArg = args[1 + argIndex(rParam, "size")];
          const auto &sizeStripped = strip(sizeArg, {"LValueToRValue"});
          V size;
          if (provider && kindOf(sizeStripped) == "MemberExpr") {
            auto [owner, idx, members] = memberOf(sizeStripped);
            const auto kind = members[static_cast<size_t>(idx)][0].s;
            need(std::count(entryChild.begin(), entryChild.end(), owner.s) && qual(sizeStripped) == "size_t" &&
                     (kind == "ulong" || kind == "ullong" || kind == "uint"),
                 "release size is not a size member of the entry record");
            size = V{V("member"), V(idx)};
          } else {
            size = V(literalSize(sizeArg));
          }
          const Value *ptr = &strip(args[1 + argIndex(rParam, "base")], {"BitCast"});
          int64_t offset = 0;
          if (kindOf(*ptr) == "BinaryOperator") {
            need(KS(*ptr, "opcode") == "+", "unsupported released pointer");
            const auto &in = inner(*ptr);
            if (in.size() != 2) structural();
            const auto &lhs = strip(in[0]);
            const auto &rhs = strip(in[1]);
            need(kindOf(lhs) == "CStyleCastExpr" && is(lhs, "castKind", "BitCast") &&
                     (qual(lhs) == "char *" || qual(lhs) == "unsigned char *") && kindOf(rhs) == "IntegerLiteral",
                 "unsupported released pointer displacement");
            offset = pyint(K(rhs, "value"));
            ptr = &child(lhs);
          }
          V base = owned(*ptr);
          if (base.isNull()) base = V(ref(*ptr));
          need(owners.contains(base), "release operand is not a tracked pointer");
          events.push_back(V{V("release"), base, d, size, V(offset), V(line(n))});
          return false;
        }
        if (k == "IfStmt") {
          const auto &in = inner(n);
          if (in.size() < 2) structural();
          const auto &test = in[0];
          const bool neg = kindOf(test) == "UnaryOperator" && KS(test, "opcode") == "!";
          const auto &operand_ = neg ? child(test) : test;
          if (provider && !entry.path.empty() &&
              pathLevel(operand_) == std::optional<int64_t>(static_cast<int64_t>(entry.path.size()))) {
            // L3d: the actual null test of the receiver path selects the root's alternative.
            events.push_back(V{V("test"), V{V("receiver")}, V(line(test))});
            const auto *l = live.find(V{V("receiver")});
            if ((l && l->truthy()) != neg) return visit(in[1]);
            for (size_t j = 2; j < in.size(); ++j)
              if (visit(in[j])) return true;
            return false;
          }
          V var = owned(operand_);
          if (var.isNull()) var = V(ref(operand_));
          need(owners.contains(var), "branch does not test an acquired pointer");
          events.push_back(V{V("test"), var, V(line(test))});
          const auto *l = live.find(var);
          const bool on = l ? l->truthy() : false;
          if (on != neg) return visit(in[1]);
          for (size_t j = 2; j < in.size(); ++j)
            if (visit(in[j])) return true;
          return false;
        }
        if (k == "ReturnStmt" && provider && entry.scalar) {
          if (!entry.predicate.empty()) {
            bool bit = false;
            for (const auto &[atom,node] : entry.predicate) {
              if (atom == "live") {
                bit = live.find(V{V("receiver")})->truthy();
                events.push_back(V{V("test"),V(entry.receiver),V(line(*node))});
              } else {
                const auto choice = next();
                if (!choice) throw MoreChoices{};
                const llvm::StringRef name(atom);
                bit = *choice != (name.starts_with("zero:") || name.starts_with("ne:") || name.starts_with("eq0:"));
                events.push_back(V{V("choose")});
              }
              if (bit != entry.conjunction) break;
            }
            events.push_back(V{V("return"),V(bit ? 1 : 0)});
            return true;
          }
          // An int result: an integer literal, possibly negated.
          need(G(n, "inner") != nullptr, "record provider returns only integer literals");
          const auto &value = child(n);
          const bool negative = is(value, "kind", "UnaryOperator") && is(value, "opcode", "-");
          const auto &literal = strip(negative ? child(value) : value);
          need(is(literal, "kind", "IntegerLiteral"), "record provider returns only integer literals");
          const auto &raw = K(literal, "value");
          std::string digits = raw.getAsInteger() ? std::to_string(*raw.getAsInteger())
                                                  : raw.getAsString() ? raw.getAsString()->str() : std::string();
          if (digits.empty()) structural();
          events.push_back(V{V("return"), pyintV(negative ? "-" + digits : digits)});
          return true;
        }
        if (k == "ReturnStmt" && provider) {
          need(!G(n, "inner"), "void provider returns a value");
          events.push_back(V{V("return"), V()});
          return true;
        }
        if (k == "ReturnStmt") {
          const auto &value = child(n);
          if (kindOf(value) == "IntegerLiteral") {
            events.push_back(V{V("return"), pyintJ(K(value, "value"))});
          } else {
            const V local(ref(value));
            need(locals.contains(local), "returned local is not a typed member result");
            events.push_back(V{V("return"), V{V("event"), locals.at(local)}});
          }
          return true;
        }
        refuse("unaccounted executable source operation " + k);
      };
      if (!visit(body)) {
        need(provider && !factory, "incomplete closed function path");
        events.push_back(V{V("return"), V()});
      }
      return events;
    };
    std::function<void(std::vector<bool>)> explore = [&](std::vector<bool> choices) {
      context = "source:";
      for (bool c : choices) context += c ? 'T' : 'F';
      try {
        auto events = sourcePath(choices);
        paths.push_back({choices, std::move(events)});
      } catch (MoreChoices &) {
        need(choices.size() < 12, "too many acquisition outcomes");
        for (bool flag : {true, false}) {
          auto more = choices;
          more.push_back(flag);
          explore(more);
        }
      }
    };
    explore({});

    // ---- graph ----
    std::vector<std::vector<std::vector<std::string>>> blocks;
    std::vector<std::vector<std::string>> headers;
    {
      // The reader's alphabet is ASCII, read with Python's ASCII line-break,
      // whitespace and int() rules exactly. Beyond ASCII, Python's str and int()
      // apply Unicode tables (line breaks, whitespace, digits such as "１"); this
      // reader refuses such text instead of approximating them. Not an obligation
      // of the Python checker, so not a traced `need`: a refusal of the reader's
      // input (the trace's `refused`), classified in qualification.
      if (!std::all_of(graph.begin(), graph.end(), [](char c) { return static_cast<unsigned char>(c) < 0x80; }))
        refuse("graph text outside the configured alphabet");
      for (auto raw : splitlines(graph)) {
        auto w = words(raw);
        if (w.size() == 2 && w[0] == "block" && w[1] == std::to_string(blocks.size())) blocks.push_back({});
        else if (!blocks.empty()) blocks.back().push_back(w);
        else headers.push_back(w);
      }
    }
    auto headerIs = [](const std::vector<std::string> &h, const char *k) { return !h.empty() && h[0] == k; };
    auto hw = [](const std::vector<std::string> &h, size_t k) -> const std::string & {
      if (k >= h.size()) structural();
      return h[k];
    };
    if (provider && entry.direct) {
      // DC1 (allocator_correspondence DIRECT_GRAPH_TOKENS): only DirectRecord.lean's covered subset.
      static const std::set<std::string> allowed{
          "crust-ir", "scalar_function", "typed_record", "aggregate_borrow", "owned_field", "entry_record",
          "entry_descriptor", "entry_child", "receiver", "entry_scalar", "entry_relation", "exit_relation",
          "entry_initialized", "resize_preserves_prefix", "provider_input", "source_region", "source_disjoint",
          "source_unshared", "path_facts", "input_value", "allocator_instance", "size_bits", "extent_literal", "slot",
          "block", "shared", "exclusive", "end", "load_member", "test_pointer", "load_descriptor", "define_int",
          "store_member", "store_value", "load_value", "value_add", "value_sub", "value_mul", "value_div", "value_set",
          "copy_bytes", "move", "set_null", "edges", "return", "return_int", "present", "compare_branch",
          "resize_child", "branch_value", "unreachable"};
      std::set<std::string> bad;
      for (const auto &h : headers) if (!h.empty() && !allowed.count(h[0]) &&
          !(entry.pathNullable && h[0] == "entry_root_nullable")) bad.insert(h[0]);
      for (const auto &b : blocks) for (const auto &x : b) if (!x.empty() && !allowed.count(x[0])) bad.insert(x[0]);
      std::string list;
      for (const auto &x : bad) list += (list.empty() ? "" : ",") + x;
      need(bad.empty(), "operation outside the direct-record subset: " + list);
    }
    VMap kinds, extents, alignments, ownedRows;
    std::vector<std::string> instances;
    std::vector<std::vector<std::string>> recordRows, storage;
    size_t ownedFieldHeaders = 0;
    for (const auto &h : headers) {
      if (h.empty()) structural();  // `h[0]` on an empty header line
      if (headerIs(h, "slot")) kinds.set(V(hw(h, 1)), V(hw(h, 2)));
      if (headerIs(h, "extent_literal")) extents.set(V(hw(h, 1)), pyintV(hw(h, 2)));
      if (headerIs(h, "allocator_instance")) instances.push_back(hw(h, 1));
      if (h[0] == "typed_record" || h[0] == "integer_record") recordRows.push_back(h);
      if (headerIs(h, "allocator_alignment")) alignments.set(V(hw(h, 1)), pyintV(hw(h, 2)));
      if (headerIs(h, "aggregate_storage") || (provider && headerIs(h, borrowing ? "aggregate_borrow" : "aggregate_drop")) ||
          (factory && headerIs(h, "aggregate_result")))
        storage.push_back(h);
      if (headerIs(h, "owned_field")) {
        ownedRows.set(V(hw(h, 1)), V{V(hw(h, 2)), pyintV(hw(h, 3))});
        ++ownedFieldHeaders;
      }
    }
    std::vector<std::string> children;
    if (!storage.empty()) children.assign(storage[0].begin() + std::min<size_t>(3, storage[0].size()), storage[0].end());
    {
      bool ok = storage.size() <= 1 && ownedRows.size() == ownedFieldHeaders;
      if (ok && !storage.empty()) {
        std::vector<std::string> sortedChildren = children, ownedKeys;
        for (const auto &kv : ownedRows.items) ownedKeys.push_back(kv.first.s);
        std::sort(sortedChildren.begin(), sortedChildren.end());
        std::sort(ownedKeys.begin(), ownedKeys.end());
        ok = (hw(storage[0], 2) == "default" || provider || factory) && sortedChildren == ownedKeys;
      }
      need(ok, "owned members differ from the record's children");
    }
    V row, members;
    if (!typedTags.empty()) {
      need(typedTags.size() == 1, "one configured record per invocation");
      auto l = layout(typedTags[0]);
      row = l.row;
      members = l.members;
      std::vector<V> rr;
      for (const auto &h : recordRows) rr.push_back(wordsV(h));
      need(V::list(rr) == V::list({row}), "configured record layout differs from the source declaration");
      const auto *declared = G(aParam, "alignment");
      bool ok = true;
      for (const auto &kv : alignments.items) {
        const bool equal = declared && declared->getAsInteger() && V(*declared->getAsInteger()) == kv.second;
        ok = ok && equal && std::count(instances.begin(), instances.end(), kv.first.s);
      }
      need(ok, "alignment premise differs from the declared acquisition contract");
    } else {
      need(recordRows.empty() && alignments.size() == 0, "typed record premise without typed source access");
      members = V::list({});
    }
    {
      bool ok = headers.size() >= 2 && headers[0] == std::vector<std::string>{"crust-ir", "1"} &&
                headers[1].size() == 3 && headers[1][0] == "scalar_function" &&
                headers[1][1] == (provider ? (entry.scalar ? "int" : "void") : factory ? "pointer" : "int");
      // The reference evaluates headers[1][2] unconditionally: fewer than two header lines, or a
      // short second one, is structural there (an index error), and so here.
      if (headers.size() < 2 || headers[1].size() < 3) structural();
      static const std::set<std::string> common{"crust-ir", "scalar_function", "allocator_instance", "size_bits",
                                                "extent_literal", "slot", "typed_record", "integer_record",
                                                "allocator_alignment", "aggregate_storage", "owned_field"};
      const std::set<std::string> forProvider{borrowing ? "aggregate_borrow" : "aggregate_drop", "entry_record",
                                              "entry_descriptor", "entry_child"};
      const auto mode = borrowing ? KS(K(caller, "parameter"), "mode") : std::string();
      static const std::set<std::string> forFactory{"aggregate_result", "exit_record", "exit_descriptor", "exit_child",
                                                    "owned_extent", "token", "designator"};
      for (const auto &h : headers)
        ok = ok && (common.count(h[0]) || (provider && forProvider.count(h[0])) || (factory && forFactory.count(h[0])) ||
                    (borrowing && h == std::vector<std::string>{"receiver", mode}) ||
                    (provider && entry.hasInterface && (h[0] == "interface_table" || h[0] == "entry_interface")) ||
                    (provider && (!entry.path.empty() || entry.pathNullable) && h == std::vector<std::string>{"entry_root_nullable"}) ||
                    (provider && (h[0] == "provider_input" || h[0] == "entry_scalar" || h[0] == "entry_relation" ||
                                  h[0] == "path_facts" || h[0] == "input_value" || h[0] == "exit_relation" ||
                                  h[0] == "entry_initialized" || h[0] == "resize_preserves_prefix" ||
                                  h[0] == "source_region" || h[0] == "source_disjoint" || h[0] == "source_unshared")));
      std::set<std::string> distinct(instances.begin(), instances.end());
      ok = ok && instances.size() == distinct.size() && instances.size() == formals.size() + (provider ? 1 : 0);
      for (const auto &i : instances) ok = ok && kinds.contains(V(i)) && kinds.at(V(i)) == V("allocator");
      for (const auto &kv : extents.items) ok = ok && kinds.contains(kv.first) && kinds.at(kv.first) == V("symbol");
      std::vector<std::string> slotIds;
      for (const auto &h : headers)
        if (h[0] == "slot") slotIds.push_back(hw(h, 1));
      for (size_t k = 0; ok && k < std::max(slotIds.size(), kinds.size()); ++k)
        ok = k < slotIds.size() && k < kinds.size() && slotIds[k] == std::to_string(k);
      ok = ok && slotIds.size() == kinds.size();
      if (provider) {  // the provider_input headers are exactly the contract's formals, in order
        std::vector<std::vector<std::string>> declared, expected;
        for (const auto &h : headers)
          if (h[0] == "provider_input") declared.push_back(h);
        if (const auto *list = O(K(caller, "parameter")).getArray("inputs"))
          for (const auto &x : *list)
            expected.push_back({"provider_input", std::to_string(*K(x, "parameter").getAsInteger()), KS(x, "kind")});
        ok = ok && declared == expected;
        // M2b: entry_scalar rows name exactly the contract's scalar members, in order, each with its own
        // fresh symbol slot (no extent literal); entry_relation rows are exactly the contract's relations.
        std::vector<std::string> scalarRows, symbols;
        std::vector<std::vector<std::string>> relationRows;
        bool wellFormed = true;
        for (const auto &h : headers) {
          if (h[0] == "entry_scalar") {
            wellFormed = wellFormed && h.size() == 3;
            if (h.size() == 3) { scalarRows.push_back(h[1]); symbols.push_back(h[2]); }
          }
          if (h[0] == "entry_relation") relationRows.push_back(h);
        }
        std::vector<std::string> wanted;
        for (auto m : entry.scalarMembers) wanted.push_back(std::to_string(m));
        std::set<std::string> distinctSymbols(symbols.begin(), symbols.end());
        ok = ok && wellFormed && scalarRows == wanted && distinctSymbols.size() == symbols.size() &&
             relationRows == entry.relationRows;
        for (const auto &k : symbols)
          ok = ok && kinds.contains(V(k)) && kinds.at(V(k)) == V("symbol") && !extents.contains(V(k));
        // M4: the declared exit relations and initialized-prefix member, exactly, in order.
        std::vector<std::vector<std::string>> exitRows, initializedRows;
        for (const auto &h : headers) {
          if (h[0] == "exit_relation") exitRows.push_back(h);
          if (h[0] == "entry_initialized") initializedRows.push_back(h);
        }
        ok = ok && exitRows == entry.exitRows && initializedRows == entry.initializedRows;
      }
      // M5: the byte-source premises, exactly as declared.
      if (provider) {
        std::vector<std::vector<std::string>> sourceRows;
        for (const auto &h : headers)
          if (h[0] == "source_region" || h[0] == "source_disjoint" || h[0] == "source_unshared") sourceRows.push_back(h);
        ok = ok && sourceRows == entry.sourceRows;
      }
      // L3c: the interface table and the premised interface, exactly as configured and declared.
      if (provider) {
        std::vector<std::vector<std::string>> rows, wanted;
        for (const auto &h : headers)
          if (h[0] == "interface_table" || h[0] == "entry_interface") rows.push_back(h);
        if (entry.hasInterface) {
          std::vector<std::pair<int64_t, int64_t>> bySlot;
          for (const auto &[id, x] : entry.slots) bySlot.emplace_back(std::get<1>(x), std::get<2>(x));
          std::stable_sort(bySlot.begin(), bySlot.end(),
                           [](const auto &a, const auto &b) { return a.first < b.first; });
          std::vector<std::string> row{"entry_interface"};
          for (const auto &[o, id] : bySlot) row.push_back(std::to_string(o) + ":" + std::to_string(id));
          wanted = {{"interface_table", "0", std::to_string(entry.table)}, row};
        }
        ok = ok && rows == wanted;
        // L3d: declared exactly when the contract's access path is nullable.
        size_t nullableRows = 0;
        for (const auto &h : headers) nullableRows += !h.empty() && h[0] == "entry_root_nullable";
        ok = ok && nullableRows == (entry.pathNullable ? 1u : 0u);
      }
      // M4 (R5): declared exactly when the program resizes through an interface that preserves the prefix.
      {
        size_t declared = 0;
        for (const auto &h : headers) declared += h.size() >= 1 && h[0] == "resize_preserves_prefix";
        bool resizes = false;
        for (const auto &b : blocks) resizes = resizes || (!b.empty() && !b.back().empty() && b.back()[0] == "resize_child");
        const bool preserves = zParam && is(*zParam, "preserves", "prefix") && resizes;
        bool exact = true;
        for (const auto &h : headers)
          if (!h.empty() && h[0] == "resize_preserves_prefix") exact = exact && h.size() == 1;
        ok = ok && exact && declared == (preserves ? 1u : 0u);
      }
      need(ok, "unexpected graph prerequisites");
    }
    auto memberOps = [&](const std::vector<std::string> &w,
                         const std::function<void(const std::string &, int64_t, int64_t, const std::vector<std::string> &)>
                             &kindCheck) -> int64_t {
      const auto idx = pyintStr(hw(w, 3));
      const auto n = static_cast<int64_t>(members.size());
      need(hw(w, 2) == "0" && idx < n, "member outside the configured record");
      if (idx < -n) structural();  // Python: IndexError
      const auto &m = members[static_cast<size_t>(idx < 0 ? idx + n : idx)];  // Python negative indexing
      kindCheck(m[0].s, m[1].i, m[2].i, w);
      return idx;
    };

    // Declarations used by the graph interpreter (Python defines them before it runs).
    VSet tokensDeclared;
    for (const auto &h : headers)
      if (headerIs(h, "token")) tokensDeclared.add(V(hw(h, 1)));
    VSet produced;
    VMap designators;
    VMap designatorNames;
    size_t designatorHeaders = 0;
    for (const auto &h : headers)
      if (headerIs(h, "designator")) designatorNames.set(V(hw(h, 1)), V(hw(h, 2))), ++designatorHeaders;
    VMap binding;
    for (size_t k = 0; k < std::min(formals.size(), instances.size()); ++k) binding.set(V(formals[k]), V(instances[k]));
    if (provider) {
      if (storage.size() != 1) structural();
      const auto &drop = storage[0];
      std::map<std::string, std::vector<std::string>> decl;
      for (const auto &h : headers)
        if (h[0] == "entry_record" || h[0] == "entry_descriptor" || h[0] == "entry_child")
          decl[h[0]] = std::vector<std::string>(h.begin() + 1, h.end());
      VMap literal;
      for (const auto &h : headers)
        if (headerIs(h, "extent_literal")) literal.set(V(hw(h, 1)), pyintV(hw(h, 2)));
      bool ok = decl.size() == 3 && instances == std::vector<std::string>{hw(drop, 2)};
      if (ok) {
        const auto &er = decl["entry_record"], &ed = decl["entry_descriptor"], &ec = decl["entry_child"];
        ok = er.size() >= 4 && er[0] == hw(drop, 1) && er[1] == hw(drop, 2);
        if (ok) {
          const auto *l = literal.find(V(er[2]));
          ok = l && *l == V(entry.size) && er[3] == std::to_string(*O(*entry.spec).getInteger("alignment")) &&
               ed == std::vector<std::string>{std::to_string(entry.descriptor), hw(drop, 2)} &&
               ec == std::vector<std::string>{hw(drop, 3), std::to_string(entry.extent),
                                              truthyKey(*entry.spec, "nullable") ? "nullable" : "live"} &&
               std::vector<std::string>(drop.begin() + 3, drop.end()) == std::vector<std::string>{ec[0]};
          if (ok) {
            const auto *o = ownedRows.find(V(hw(drop, 3)));
            ok = o && *o == V{V("0"), V(entry.owned)};
          }
        }
      }
      need(ok, "entry declarations differ from the consumed-record contract");
      binding.set(V{V("entry"), V("storage")}, V(hw(drop, 2)));
    }
    need(designatorNames.size() == designatorHeaders && [&] {
      std::set<std::string> v;
      for (const auto &kv : designatorNames.items) v.insert(kv.second.s);
      return v.size() == designatorNames.size();
    }(), "duplicate function designator");
    if (factory) {
      if (storage.size() != 1) structural();
      const auto &res = storage[0];
      std::map<std::string, std::vector<std::string>> decl;
      for (const auto &h : headers)
        if (h[0] == "exit_record" || h[0] == "exit_descriptor" || h[0] == "exit_child")
          decl[h[0]] = std::vector<std::string>(h.begin() + 1, h.end());
      VMap literal;
      for (const auto &h : headers)
        if (headerIs(h, "extent_literal")) literal.set(V(hw(h, 1)), pyintV(hw(h, 2)));
      std::vector<std::string> bits;
      for (const auto &h : headers)
        if (headerIs(h, "size_bits")) bits.push_back(hw(h, 1));
      bool ok = decl.size() == 3 && instances == std::vector<std::string>{hw(res, 2)};
      if (ok) {
        const auto &er = decl["exit_record"], &ed = decl["exit_descriptor"], &ec = decl["exit_child"];
        ok = er.size() >= 4 && er[0] == hw(res, 1) && er[1] == hw(res, 2);
        if (ok) {
          const auto *l = literal.find(V(er[2]));
          ok = l && *l == V(entry.size) && er[3] == std::to_string(*O(*entry.spec).getInteger("alignment")) &&
               ed == std::vector<std::string>{std::to_string(entry.descriptor), hw(res, 2)} &&
               ec == std::vector<std::string>{hw(res, 3), std::to_string(entry.extent)} &&
               std::vector<std::string>(res.begin() + 3, res.end()) == std::vector<std::string>{ec[0]};
          if (ok) {
            const auto *o = ownedRows.find(V(hw(res, 3)));
            ok = o && *o == V{V("0"), V(entry.owned)};
          }
          if (ok) {
            std::vector<std::vector<std::string>> extentsDecl;
            for (const auto &h : headers)
              if (headerIs(h, "owned_extent")) extentsDecl.push_back(std::vector<std::string>(h.begin() + 1, h.end()));
            ok = extentsDecl == std::vector<std::vector<std::string>>{{hw(res, 3), "0", std::to_string(entry.extent)}};
          }
          for (const auto &t : tokensDeclared.items)
            ok = ok && kinds.contains(t) && kinds.at(t) == V("symbol") && !literal.contains(t);
          for (const auto &h : headers)
            if (headerIs(h, "token")) {
              if (bits.empty()) structural();
              ok = ok && hw(h, 2) == bits[0];
            }
          ok = ok && tokensDeclared.size() == static_cast<size_t>(entry.input.has_value());
        }
      }
      need(ok, "exit declarations differ from the exported-record contract");
    }

    // ---- graph paths ----
    VMap tokens;
    auto graphPath = [&](const std::vector<bool> &choiceList) -> std::vector<V> {
      size_t cursor = 0;
      auto next = [&]() -> std::optional<bool> {
        if (cursor < choiceList.size()) return choiceList[cursor++];
        return std::nullopt;
      };
      std::vector<V> events;
      VMap defs, live, loans;
      produced = VSet{};
      size_t pc = 0;
      std::vector<std::string> current;  // L3c: the receiver's current scalar symbols
      std::set<std::string> seenSymbols;
      for (const auto &h : headers)
        if (h.size() >= 3 && h[0] == "entry_scalar") current.push_back(h[2]);
      seenSymbols.insert(current.begin(), current.end());  // a fresh symbol is none of the entry's
      if (provider) {
        const std::optional<std::string> childSlot =
            ownedRows.size() ? std::optional<std::string>(ownedRows.items[0].first.s) : std::nullopt;
        if (!entry.path.empty() || entry.pathNullable) {  // L3d: the root's alternative, chosen at entry (as on the source side)
          const auto rootLive = entry.pathNullable ? next() : std::optional<bool>(true);
          need(rootLive.has_value() && !storage.empty(), "graph entry root differs from the contract");
          live.set(V(hw(storage[0], 1)), V(*rootLive));
        }
        std::optional<bool> ok = truthyKey(*entry.spec, "nullable") ? next() : std::optional<bool>(true);
        need(childSlot.has_value() && ok.has_value(), "graph entry child differs from the contract");
        live.set(V(*childSlot), V(*ok));
      }
      for (;;) {
        if (pc >= blocks.size()) structural();
        const auto &ops = blocks[pc];
        bool transferred = false;
        for (size_t j = 0; j < ops.size(); ++j) {
          std::vector<std::string> w = ops[j];
          if (w.empty()) structural();
          const auto op = w[0];
          if (op == "dispatch" && provider) {
            // L3c: dispatch SLOT RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO
            need(j == ops.size() - 1 && w.size() == 11, "malformed dispatch");
            auto split = [](const std::string &x) {
              std::vector<std::string> out;
              if (x == "-") return out;
              std::istringstream in(x);
              for (std::string item; std::getline(in, item, ',');) out.push_back(item);
              return out;
            };
            const auto cur = split(w[5]), fresh = split(w[6]);
            bool ok = !storage.empty() && w[2] == hw(storage[0], 1) && cur == current && fresh.size() == current.size() &&
                      std::set<std::string>(fresh.begin(), fresh.end()).size() == fresh.size();
            for (const auto &x : fresh)
              ok = ok && kinds.contains(V(x)) && kinds.at(V(x)) == V("symbol") && !seenSymbols.count(x) &&
                   !extents.contains(V(x));
            need(ok, "dispatch receiver or symbols differ from the entry");
            seenSymbols.insert(fresh.begin(), fresh.end());
            current = fresh;
            std::vector<V> gargs;
            for (const auto &x : split(w[4])) {
              const auto colon = x.find(':');
              if (colon == std::string::npos) structural();
              const auto k_ = x.substr(0, colon), v_ = x.substr(colon + 1);
              gargs.push_back(k_ == "s" ? V{V("s"), pyintV(v_)} : V{V("v"), V(v_)});
            }
            V gtest;
            std::string target;
            if (w[7] == "none") {
              need(w[9] == w[10], "a dispatch statement has one successor");
              target = w[9];
            } else {
              const auto colon = w[7].find(':');
              if (colon == std::string::npos) structural();
              auto ok2 = next();
              need(ok2.has_value(), "graph dispatch tests differ from source");
              gtest = V{V(w[7].substr(0, colon)), pyintV(w[7].substr(colon + 1))};
              target = *ok2 ? w[9] : w[10];
            }
            events.push_back(V{V("dispatch"), pyintV(w[1]), pyintV(w[3]), V::list(gargs), gtest,
                               pyintV(llvm::StringRef(w[8]).substr(1))});
            const auto t = pyintStr(target);
            need(static_cast<int64_t>(pc) < t && t < static_cast<int64_t>(blocks.size()), "unsupported control edge");
            pc = static_cast<size_t>(t);
            transferred = true;
            break;
          }
          if ((op == "call" || op == "call_nullable") && provider) {  // M1.2: call_nullable, the same fields
            // M1: call RECV PROVIDER ARGS CURRENT FRESH TEST @L YES NO (the dispatch form without the slot)
            need(j == ops.size() - 1 && w.size() == 10, "malformed call");
            auto split = [](const std::string &x) {
              std::vector<std::string> out;
              if (x == "-") return out;
              std::istringstream in(x);
              for (std::string item; std::getline(in, item, ',');) out.push_back(item);
              return out;
            };
            const auto cur = split(w[4]), fresh = split(w[5]);
            bool ok = !storage.empty() && w[1] == hw(storage[0], 1) && cur == current && fresh.size() == current.size() &&
                      std::set<std::string>(fresh.begin(), fresh.end()).size() == fresh.size();
            for (const auto &x : fresh)
              ok = ok && kinds.contains(V(x)) && kinds.at(V(x)) == V("symbol") && !seenSymbols.count(x) &&
                   !extents.contains(V(x));
            need(ok, "call receiver or symbols differ from the entry");
            seenSymbols.insert(fresh.begin(), fresh.end());
            current = fresh;
            std::vector<V> gargs;
            for (const auto &x : split(w[3])) {
              const auto colon = x.find(':');
              if (colon == std::string::npos) structural();
              const auto k_ = x.substr(0, colon), v_ = x.substr(colon + 1);
              gargs.push_back(k_ == "s" ? V{V("s"), pyintV(v_)} : V{V("v"), V(v_)});
            }
            V gtest;
            std::string target;
            if (w[6] == "none") {
              need(w[8] == w[9], "a call statement has one successor");
              target = w[8];
            } else {
              const auto colon = w[6].find(':');
              if (colon == std::string::npos) structural();
              auto ok2 = next();
              need(ok2.has_value(), "graph call tests differ from source");
              gtest = V{V(w[6].substr(0, colon)), pyintV(w[6].substr(colon + 1))};
              target = *ok2 ? w[8] : w[9];
            }
            events.push_back(V{V("call"), pyintV(w[2]), V::list(gargs), gtest, pyintV(llvm::StringRef(w[7]).substr(1)),
                               V(op == "call_nullable")});
            const auto t = pyintStr(target);
            need(static_cast<int64_t>(pc) < t && t < static_cast<int64_t>(blocks.size()), "unsupported control edge");
            pc = static_cast<size_t>(t);
            transferred = true;
            break;
          }
          if (op == "try_alloc_sized" || op == "present" || op == "edges" || op == "query" || op == "compare_branch") {
            need(j == ops.size() - 1, "misplaced control transfer");
            std::string target;
            if (op == "edges" && w.size() == 3 && provider && (!entry.predicate.empty() || !entry.memberReads.empty() || !entry.imported.empty())) {
              // S2: either successor, paired with the source's unmodelled condition.
              auto ok = next();
              need(ok.has_value(), "graph branches differ from source");
              events.push_back(V{V("choose")});
              target = *ok ? w[1] : w[2];
            } else if (op == "edges") {
              if (w.size() != 2) structural();
              target = w[1];
            } else if ((op == "query" || op == "compare_branch") && (factory || (provider && entry.arith))) {
              auto ok = next();
              need(ok.has_value(), "graph branches differ from source");
              if (op == "query") {
                if (w.size() != 5) structural();
                events.push_back(V{V("query"), V(w[1]), pyintV(llvm::StringRef(w[2]).substr(1))});
                target = *ok ? w[3] : w[4];
              } else {
                if (w.size() != 7) structural();
                auto gop = [&](const std::string &x) -> V {
                  auto colon = x.find(':');
                  if (colon == std::string::npos || x.find(':', colon + 1) != std::string::npos) structural();
                  const auto k_ = x.substr(0, colon), v_ = x.substr(colon + 1);
                  return k_ == "v" ? V{V("v"), V(v_)} : V{V("c"), pyintV(v_)};
                };
                events.push_back(V{V("compare"), V(w[1]), gop(w[2]), gop(w[3]), pyintV(llvm::StringRef(w[4]).substr(1))});
                target = *ok ? w[5] : w[6];
              }
            } else if (op == "present") {
              if (w.size() != 5) structural();
              events.push_back(V{V("test"), V(w[1]), pyintV(llvm::StringRef(w[2]).substr(1))});
              const auto *l = live.find(V(w[1]));
              target = (l && l->truthy()) ? w[3] : w[4];
            } else {
              V dest;
              if (w.size() == 11) {
                need(w[4] == "field", "malformed acquisition destination");
                dest = V{V(w[5]), V(w[6]), pyintV(w[7])};
                std::vector<std::string> shortened(w.begin(), w.begin() + 4);
                shortened.insert(shortened.end(), w.begin() + 8, w.end());
                w = shortened;
              }
              if (w.size() != 7) structural();
              const auto &slot = w[1], &inst = w[2], &key = w[3], &loc = w[4], &yes = w[5], &no = w[6];
              {
                bool ok = j >= 1 && !ops[j - 1].empty() && ops[j - 1][0] == "allocator_require";
                if (ok) ok = hw(ops[j - 1], 2) == inst && hw(ops[j - 1], 3) == loc;
                ok = ok && kinds.contains(V(slot)) && kinds.at(V(slot)) == V("owner") && yes == no;
                need(ok, "acquisition lacks its descriptor check");
              }
              auto ok = next();
              need(ok.has_value(), "graph acquisitions differ from source");
              live.set(V(slot), V(*ok));
              if (!storage.empty() && slot == hw(storage[0], 1))
                for (const auto &c : children) live.set(V(c), V(false));
              V size;
              if (factory && kinds.contains(V(key)) && kinds.at(V(key)) == V("extent")) size = V{V("v"), V(key)};
              else size = extents.at(V(key));
              events.push_back(V{V("acquire"), V(slot), V(hw(ops[j - 1], 1)), size, pyintV(llvm::StringRef(loc).substr(1)), dest});
              target = yes;
            }
            const auto t = pyintStr(target);
            need(static_cast<int64_t>(pc) < t && t < static_cast<int64_t>(blocks.size()), "unsupported control edge");
            pc = static_cast<size_t>(t);
            transferred = true;
            break;
          }
          if (op == "resize_child" && !resizes.empty()) {
            // M3: both outcomes continue to one block that is only the result's null test.
            bool shaped = j == ops.size() - 1 && w.size() == 9 && kinds.contains(V(w[2])) &&
                          kinds.at(V(w[2])) == V("owner") && w[7] == w[8];
            int64_t t = 0;
            if (shaped) {
              t = pyintStr(w[7]);
              shaped = static_cast<int64_t>(pc) < t && t < static_cast<int64_t>(blocks.size()) &&
                       blocks[static_cast<size_t>(t)].size() == 1 && blocks[static_cast<size_t>(t)][0].size() >= 2 &&
                       blocks[static_cast<size_t>(t)][0][0] == "present" && blocks[static_cast<size_t>(t)][0][1] == w[2];
            }
            need(shaped, "resize lacks its null test");
            auto ok = next();
            need(ok.has_value(), "graph resizes differ from source");
            live.set(V(w[2]), V(*ok));
            if (*ok) live.set(V(w[1]), V(false));
            events.push_back(V{V("resize"), V(w[2]), V(w[3]), V(w[1]), V{V("v"), V(w[4])}, V{V("v"), V(w[5])},
                               pyintV(llvm::StringRef(w[6]).substr(1))});
            pc = static_cast<size_t>(t);
            transferred = true;
            break;
          }
          if (op == "return_value") {
            need(j == ops.size() - 1 && w.size() == 3, "malformed return");
            events.push_back(V{V("return"), defs.at(V{V(w[1]), V(w[2])})});
            return events;
          }
          if (op == "return_int") {
            need(j == ops.size() - 1 && w.size() == 2, "malformed return");
            events.push_back(V{V("return"), pyintV(w[1])});
            return events;
          }
          if (op == "return") {
            need((provider || factory) && j == ops.size() - 1 && w.size() == 1, "malformed return");
            if (factory) {
              need(!events.empty() && (events.back()[0] == V("export_null") || events.back()[0] == V("export")),
                   "factory return without its result");
            } else {
              events.push_back(V{V("return"), V()});
            }
            return events;
          }
          const V loc = pyintV(llvm::StringRef(w.back()).substr(1));
          const V here{V(std::to_string(pc)), V(std::to_string(j))};
          if (op == "define_int") {
            defs.set(here, pyintV(hw(w, 1)));
          } else if (op == "allocator_require") {
            need(j == ops.size() - 2, "descriptor check outside an acquisition");
          } else if (op == "set_null") {
            need(w.size() == 3, "malformed null assignment");
            live.set(V(w[1]), V(false));
            events.push_back(V{V("setnull"), V(w[1]), loc});
          } else if (op == "move") {
            need(w.size() == 4, "malformed move");
            const auto *was = live.find(V(w[1]));
            live.set(V(w[2]), was ? *was : V(false));
            live.set(V(w[1]), V(false));
            events.push_back(V{V("move"), V(w[1]), V(w[2]), loc});
          } else if (op == "allocator_copy") {
            events.push_back(V{V("copy"), V(hw(w, 1)), V(hw(w, 2)), loc});
          } else if (factory && op == "value_input") {
            need(w.size() == 4 && kinds.contains(V(w[2])) && kinds.at(V(w[2])) == V("symbol") &&
                     tokensDeclared.contains(V(w[2])) && !produced.contains(V(w[2])),
                 "input token produced more than once");
            produced.add(V(w[2]));
            events.push_back(V{V("input"), V(w[1]), loc});
          } else if ((factory || (provider && entry.arith)) && op == "value_set") {
            need(w.size() == 4, "malformed value assignment");
            V source_;
            if (kinds.contains(V(w[2])) && kinds.at(V(w[2])) == V("symbol") && extents.contains(V(w[2])))
              source_ = V{V("c"), extents.at(V(w[2]))};
            else source_ = V{V("v"), V(w[2])};
            events.push_back(V{V("vset"), V(w[1]), source_, loc});
          } else if (factory && op == "store_function") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need(kind == "fn" && x.size() == 7 && x[4] == std::to_string(offset * 8), "function store differs from its declaration");
            });
            events.push_back(V{V("fstore"), V(w[1]), V(idx), V(hw(w, 5)), loc});
          } else if (provider && entry.arith && op == "copy_bytes") {
            // M5: copy_bytes CHILD OFF N END SRC @L
            bool shaped = w.size() == 7 && kinds.contains(V(w[1])) && kinds.at(V(w[1])) == V("owner");
            for (size_t k2 = 2; shaped && k2 <= 4; ++k2) shaped = kinds.contains(V(w[k2])) && kinds.at(V(w[k2])) == V("extent");
            need(shaped, "copy differs from its declaration");
            events.push_back(V{V("bytecopy"), V(w[1]), V{V("v"), V(w[2])}, V{V("v"), V(w[3])}, V(w[4]), pyintV(w[5]), loc});
          } else if (provider && entry.arith &&
                     (op == "value_add" || op == "value_sub" || op == "value_mul" || op == "value_div")) {
            need(w.size() == 6 && kinds.contains(V(w[4])) && kinds.at(V(w[4])) == V("symbol") &&
                     kinds.contains(V(w[1])) && kinds.at(V(w[1])) == V("extent"),
                 "checked arithmetic differs from its declaration");
            auto aop = [&](const std::string &x) -> V {
              auto colon = x.find(':');
              if (colon == std::string::npos || x.find(':', colon + 1) != std::string::npos) structural();
              const auto k_ = x.substr(0, colon), v_ = x.substr(colon + 1);
              return k_ == "v" ? V{V("v"), V(v_)} : V{V("c"), pyintV(v_)};
            };
            events.push_back(V{V("arith"), V(op.substr(6)), aop(w[2]), aop(w[3]), V(w[1]), loc});
          } else if (provider && !entry.scalarMembers.empty() && op == "load_value") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need((kind == "uint" || kind == "ulong" || kind == "ullong") && x.size() == 8 &&
                       x[4] == std::to_string(offset * 8),
                   "value load differs from its declaration");
            });
            events.push_back(V{V("vload"), loans.at(V(hw(w, 1))), V(idx), V(hw(w, 5)), loc});
          } else if ((factory || (provider && !entry.scalarMembers.empty())) && op == "store_value") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need((kind == "uint" || kind == "ulong" || kind == "ullong") && x.size() == 7 &&
                       x[4] == std::to_string(offset * 8),
                   "value store differs from its declaration");
            });
            events.push_back(V{V("vstore"), V(w[1]), V(idx), V(hw(w, 5)), loc});
          } else if (factory && op == "export_null") {
            need(j == ops.size() - 2, "misplaced null result");
            events.push_back(V{V("export_null"), loc});
          } else if (factory && op == "export_record") {
            need(j == ops.size() - 2, "misplaced record export");
            events.push_back(V{V("export"), V(hw(w, 1)), loc});
          } else if (op == "allocator_invalidate") {
            events.push_back(V{V("invalidate"), V(hw(w, 1)), loc});
          } else if (op == "release_sized" && provider && w.size() == 12 && w[3] == "member") {
            const auto &slot = w[1], &d = w[2], &rec = w[4], &idx = w[5], &ty = w[6], &bits = w[7], &bitoff = w[8],
                       &ob = w[9], &oi = w[10];
            const auto index = pyintStr(idx);
            const auto n = static_cast<int64_t>(members.size());
            if (index < -n || index >= n) structural();  // Python: IndexError
            const auto &m = members[static_cast<size_t>(index < 0 ? index + n : index)];
            need(rec == "0" && ty == m[0].s && bits == std::to_string(m[1].i) && bitoff == std::to_string(m[2].i * 8),
                 "release size member differs from its declaration");
            events.push_back(V{V("release"), V(slot), V(d), V{V("member"), V(index)}, defs.at(V{V(ob), V(oi)}), loc});
          } else if (op == "release_sized") {
            if (w.size() != 8) structural();
            events.push_back(V{V("release"), V(w[1]), V(w[2]), defs.at(V{V(w[3]), V(w[4])}),
                               defs.at(V{V(w[5]), V(w[6])}), loc});
          } else if (op == "store_member") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t bits, int64_t offset, const std::vector<std::string> &x) {
              need(kind != "ptr" && x.size() >= 7 &&
                       std::vector<std::string>(x.begin() + 4, x.begin() + 7) ==
                           std::vector<std::string>{kind, std::to_string(bits), std::to_string(offset * 8)} &&
                       x.size() == 10,
                   "member store differs from its declaration");
            });
            const auto *value = defs.find(V{V(hw(w, 7)), V(hw(w, 8))});
            need(value && value->kind == V::Int, "member store operand is not an executed literal");
            events.push_back(V{V("store"), V(w[1]), V(idx), *value, loc});
          } else if (op == "store_pointer") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need(kind == "ptr" && x.size() == 7 && x[4] == std::to_string(offset * 8) && (x[5] == "null" || x[5] == "nonnull"),
                   "pointer store differs from its declaration");
            });
            events.push_back(V{V("pstore"), V(w[1]), V(idx), V(hw(w, 5) == "nonnull"), loc});
          } else if (op == "store_descriptor") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need(kind == "desc" && x.size() == 7 && x[4] == std::to_string(offset * 8), "descriptor store differs from its declaration");
            });
            events.push_back(V{V("dstore"), V(w[1]), V(idx), V(hw(w, 5)), loc});
          } else if (op == "load_descriptor") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t, int64_t offset, const std::vector<std::string> &x) {
              need(kind == "desc" && x.size() == 7 && x[4] == std::to_string(offset * 8), "descriptor load differs from its declaration");
            });
            events.push_back(V{V("dload"), loans.at(V(w[1])), V(idx), V(hw(w, 5)), loc});
          } else if (op == "shared") {
            if (w.size() != 4) structural();
            const auto &backing = w[1], &loan = w[2];
            if (j + 2 < ops.size() && ops[j + 1].empty()) structural();  // Python: ops[j+1][0]
            bool ok = j + 2 < ops.size() &&
                      (ops[j + 1][0] == "load_member" || ops[j + 1][0] == "test_pointer" || ops[j + 1][0] == "load_descriptor" ||
                       ops[j + 1][0] == "load_value");
            if (ok) ok = hw(ops[j + 1], 1) == loan && ops[j + 2] == std::vector<std::string>{"end", loan, w.back()} &&
                         ops[j + 1].back() == w.back();
            need(ok, "loan does not bracket exactly one member read");
            loans.set(V(loan), V(backing));
          } else if (op == "load_member" || op == "test_pointer") {
            const auto idx = memberOps(w, [&](const std::string &kind, int64_t bits, int64_t offset, const std::vector<std::string> &x) {
              need((kind == "ptr" && op == "test_pointer" && x.size() == 6 && x[4] == std::to_string(offset * 8)) ||
                       (kind != "ptr" && op == "load_member" && x.size() == 8 &&
                        std::vector<std::string>(x.begin() + 4, x.begin() + 7) ==
                            std::vector<std::string>{kind, std::to_string(bits), std::to_string(offset * 8)}),
                   "member read differs from its declaration");
            });
            defs.set(here, V{V("event"), V(events.size())});
            events.push_back(V{V(op == "load_member" ? "load" : "ptest"), loans.at(V(hw(w, 1))), V(idx), loc});
          } else if (op == "end") {
            need(loans.contains(V(hw(w, 1))), "end of an unknown loan");
            loans.erase(V(w[1]));
          } else {
            refuse("unaccounted allocator invocation operation " + op);
          }
        }
        if (!transferred) refuse("missing control transfer");
      }
    };

    auto bind = [&](const V &src, const V &slot, const char *kind) -> V {
      need(kinds.contains(slot) && kinds.at(slot) == V(kind), "graph slot kind differs from source operand");
      if (binding.contains(src)) {
        need(binding.at(src) == slot, "source operand is bound to different graph slots");
      } else {
        need(!binding.hasValue(slot), "distinct source operands share a graph slot");
        binding.set(src, slot);
      }
      return slot;
    };
    auto operand = [&](const V &src, const V &slot) -> V {
      if (src.isList() && src.size() >= 1 && src[0] == V("field")) {
        const auto *t = tokens.find(src[1]);
        need(t && *t == slot, "descriptor operand differs from the member read it uses");
        return slot;
      }
      return bind(src, slot, "allocator");
    };
    auto sameSlice = [](const V &a, const V &b, size_t from) { return slice(a, from) == slice(b, from); };
    for (const auto &[choices, expected] : paths) {
      tokens = VMap{};
      std::string tag;
      for (bool c : choices) tag += c ? 'T' : 'F';
      context = "graph:" + tag;
      auto actual = graphPath(choices);
      if (trace) {
        Object p{{"choices", tag}, {"source", toJson(V::list(expected), &names)}, {"graph", toJson(V::list(actual), &names)}};
        pathsTrace.push_back(std::move(p));
      }
      context = "compare:" + tag;
      need(actual.size() == expected.size(), "source and CFG execution sites differ");
      for (size_t position = 0; position < expected.size(); ++position) {
        const auto &s = expected[position];
        const auto &g = actual[position];
        need(s[0] == g[0], "source and CFG event kinds differ");
        const auto kind = s[0].s;
        if (kind == "acquire") {
          if (s[3].isList()) {
            need(g[3].isList() && bind(s[3][1], g[3][1], "extent").truthy(), "acquisition size local differs");
          } else {
            need(s[3] == g[3], "acquisition operand, extent or site differs");
          }
          need(bind(s[1], g[1], "owner").truthy() && operand(s[2], g[2]).truthy() && s[4] == g[4],
               "acquisition operand, extent or site differs");
          need(s[5].isNull() == g[5].isNull(), "acquisition destination differs");
          if (!s[5].isNull())
            need(bind(s[5][0], g[5][0], "owner").truthy() && g[5][1] == row[1] && s[5][1] == g[5][2] &&
                     ownedRows.contains(g[1]) && ownedRows.at(g[1]) == V{row[1], s[5][1]},
                 "acquisition destination differs");
        } else if (kind == "resize") {
          for (const auto &[x, y] : {std::pair<V, V>{s[4], g[4]}, std::pair<V, V>{s[5], g[5]}})
            need(x[0] == y[0] && bind(x[1], y[1], "extent").truthy(), "resize extent operand differs");
          need(bind(s[1], g[1], "owner").truthy() && operand(s[2], g[2]).truthy() && bind(s[3], g[3], "owner").truthy() &&
                   s[6] == g[6],
               "resize result, allocator, child or site differs");
        } else if (kind == "setnull") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2], "owned member null assignment differs");
        } else if (kind == "move") {
          need(bind(s[1], g[1], "owner").truthy() && bind(s[2], g[2], "owner").truthy() && s[3] == g[3],
               "owned member installation or extraction differs");
        } else if (kind == "release") {
          need(bind(s[1], g[1], "owner").truthy() && operand(s[2], g[2]).truthy() && sameSlice(s, g, 3),
               "release operand, size, base displacement or site differs");
        } else if (kind == "dstore") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && operand(s[3], g[3]).truthy() && s[4] == g[4],
               "descriptor member store differs");
        } else if (kind == "dload") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && s[3] == g[4], "descriptor member read differs");
          tokens.set(V(position), g[3]);
        } else if (kind == "copy") {
          need(bind(s[1], g[1], "allocator").truthy() && bind(s[2], g[2], "allocator").truthy() && s[3] == g[3],
               "descriptor copy differs");
        } else if (kind == "invalidate") {
          need(bind(s[1], g[1], "allocator").truthy() && s[2] == g[2], "descriptor write differs");
        } else if (kind == "test") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2], "null test differs");
        } else if (kind == "query") {
          need(operand(s[1], g[1]).truthy() && s[2] == g[2], "descriptor query differs");
        } else if (kind == "compare") {
          for (int k2 = 2; k2 <= 3; ++k2) {
            const auto &x = s[static_cast<size_t>(k2)];
            const auto &y = g[static_cast<size_t>(k2)];
            need(x[0] == y[0] && (x[0] == V("v") ? bind(x[1], y[1], "extent").truthy() : x == y),
                 "comparison operand differs");
          }
          need(s[1] == g[1] && s[4] == g[4], "comparison operator or site differs");
        } else if (kind == "input") {
          need(bind(s[1], g[1], "extent").truthy() && s[2] == g[2], "converted input differs");
        } else if (kind == "vset") {
          need(bind(s[1], g[1], "extent").truthy() && s[2][0] == g[2][0] &&
                   (s[2][0] == V("v") ? bind(s[2][1], g[2][1], "extent").truthy() : s[2] == g[2]) && s[3] == g[3],
               "scalar local assignment differs");
        } else if (kind == "fstore") {
          const auto *named = designatorNames.find(g[3]);
          need(named && *named == s[3], "function designator differs");
          designators.set(s[3], g[3]);
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && s[4] == g[4], "function member store differs");
        } else if (kind == "arith") {
          for (int k2 = 2; k2 <= 3; ++k2) {
            const V &x = s[k2], &y = g[k2];
            need(x[0] == y[0] && (x[0] == V("v") ? bind(x[1], y[1], "extent").truthy() : x == y),
                 "checked arithmetic operand differs");
          }
          need(s[1] == g[1] && bind(s[4], g[4], "extent").truthy() && s[5] == g[5], "checked arithmetic differs");
        } else if (kind == "vload") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && bind(s[3], g[3], "extent").truthy() && s[4] == g[4],
               "value member load differs");
        } else if (kind == "dispatch") {
          bool ok = s[3].l.size() == g[3].l.size();
          for (size_t k2 = 0; ok && k2 < s[3].l.size(); ++k2) {
            const V &x = s[3].l[k2], &y = g[3].l[k2];
            ok = x[0] == y[0] && (x[0] == V("s") ? x == y : bind(x[1], y[1], "extent").truthy());
          }
          need(ok, "dispatch argument differs");
          need(s[1] == g[1] && s[2] == g[2] && s[4] == g[4] && s[5] == g[5],
               "dispatch slot, provider, result test or site differs");
        } else if (kind == "call") {  // M1
          bool ok = s[2].l.size() == g[2].l.size();
          for (size_t k2 = 0; ok && k2 < s[2].l.size(); ++k2) {
            const V &x = s[2].l[k2], &y = g[2].l[k2];
            ok = x[0] == y[0] && (x[0] == V("s") ? x == y : bind(x[1], y[1], "extent").truthy());
          }
          need(ok, "call argument differs");
          need(s[1] == g[1] && s[3] == g[3] && s[4] == g[4] && s[5] == g[5], "call target, result test or site differs");
        } else if (kind == "bytecopy") {
          for (int k2 = 2; k2 <= 3; ++k2) {
            const V &x = s[k2], &y = g[k2];
            need(x[0] == y[0] && x[0] == V("v") && bind(x[1], y[1], "extent").truthy(),
                 "copy offset or length operand differs");
          }
          need(bind(s[1], g[1], "owner").truthy() && bind(s[4], g[4], "extent").truthy() && s[5] == g[5] && s[6] == g[6],
               "copy destination, source, end or site differs");
        } else if (kind == "vstore") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && bind(s[3], g[3], "extent").truthy() && s[4] == g[4],
               "value member store differs");
        } else if (kind == "export") {
          need(bind(s[1], g[1], "owner").truthy() && s[2] == g[2] && g[1] == V(hw(storage.at(0), 1)),
               "exported record differs");
        } else if (kind == "store" || kind == "pstore" || kind == "load" || kind == "ptest") {
          need(bind(s[1], g[1], "owner").truthy() && sameSlice(s, g, 2), "typed member access differs");
        } else {
          need(s == g, "returned result differs");
        }
      }
    }
    context = "final";
    {
      static const std::set<std::string> first{"try_alloc_sized", "present", "allocator_copy", "allocator_invalidate",
                                               "release_sized", "store_member", "store_pointer", "store_descriptor",
                                               "shared", "set_null", "query", "value_input", "value_set",
                                               "store_value", "store_function", "export_record", "value_add",
                                               "value_sub", "value_mul", "value_div"};
      bool ok = true;
      for (const auto &b : blocks)
        for (const auto &w : b) {
          if (w.empty()) continue;
          if (first.count(w[0])) ok = ok && binding.hasValue(V(hw(w, 1)));
          else if (w[0] == "move")
            for (size_t k2 = 1; k2 < std::min<size_t>(3, w.size()); ++k2) ok = ok && binding.hasValue(V(w[k2]));
          else if (w[0] == "resize_child")
            for (size_t k2 = 1; k2 < std::min<size_t>(6, w.size()); ++k2) ok = ok && binding.hasValue(V(w[k2]));
          else if (w[0] == "copy_bytes")
            for (size_t k2 = 1; k2 < std::min<size_t>(5, w.size()); ++k2) ok = ok && binding.hasValue(V(w[k2]));
          else if (w[0] == "dispatch" && w.size() > 4 && w[4] != "-") {
            std::istringstream in(w[4]);
            for (std::string item; std::getline(in, item, ',');)
              if (llvm::StringRef(item).starts_with("v:")) ok = ok && binding.hasValue(V(item.substr(2)));
          } else if ((w[0] == "call" || w[0] == "call_nullable") && w.size() > 3 && w[3] != "-") {  // M1, M1.2
            std::istringstream in(w[3]);
            for (std::string item; std::getline(in, item, ',');)
              if (llvm::StringRef(item).starts_with("v:")) ok = ok && binding.hasValue(V(item.substr(2)));
          }
        }
      need(ok, "graph uses a slot with no source operand");
    }
    if (provider) {
      need(downcasts.size() == 1 || (borrowing && downcasts.size() == 0), "provider does not name its entry record");
      if (borrowing) {
        size_t receivers = 0;
        bool matches = true;
        for (const auto &h : headers)
          if (!h.empty() && h[0] == "receiver") {
            ++receivers;
            matches = matches && h == std::vector<std::string>{"receiver", KS(K(caller, "parameter"), "mode")};
          }
        need(receivers == 1 && matches, "receiver mode differs from the borrowed-receiver contract");
      }
      // M2c: the path facts slot, and each used `size` formal bound to its scalar local.
      std::vector<std::vector<std::string>> factRows, inputRows;
      for (const auto &h : headers) {
        if (!h.empty() && h[0] == "path_facts") factRows.push_back(h);
        if (!h.empty() && h[0] == "input_value") inputRows.push_back(h);
      }
      // The facts slot is lowered for path arithmetic and, since L3c, for every premised interface (also for a
      // provider without scalars); input rows still need declared size inputs.
      if (!factRows.empty() || !inputRows.empty()) {
        bool ok = (entry.arith || entry.hasInterface) && factRows.size() == 1 && factRows[0].size() == 2 && kinds.contains(V(factRows[0][1])) &&
                  kinds.at(V(factRows[0][1])) == V("facts");
        for (const auto &h : inputRows) {
          if (!ok) break;
          ok = h.size() == 4 && !h[1].empty() && std::all_of(h[1].begin(), h[1].end(), ::isdigit);
          const auto found = ok ? entry.sizeInputs.find(std::stoll(h[1])) : entry.sizeInputs.end();
          ok = ok && found != entry.sizeInputs.end() && kinds.contains(V(h[2])) && kinds.at(V(h[2])) == V("extent") &&
               kinds.contains(V(h[3])) && kinds.at(V(h[3])) == V("symbol") &&
               bind(V(found->second), V(h[2]), "extent").truthy();
        }
        need(ok, "path arithmetic declarations differ from the provider signature");
      }
      if (downcasts.size()) {
        const V recordVar = downcasts.items[0];
        need(bind(recordVar, V(hw(storage.at(0), 1)), "owner").truthy() &&
                 bind(V{V("child"), recordVar, V(entry.owned)}, V(hw(storage.at(0), 3)), "owner").truthy(),
             "downcast record is not the entry record");
      }
    }
    if (trace)
      for (const auto &kv : binding.items) bindingTrace.push_back(kv);
    for (const auto &[slot, recIdx] : ownedRows.items) {
      if (borrowing && downcasts.size() == 0) break;  // an unnamed borrowed receiver touches neither record nor child
      std::vector<V> tokens_;
      for (const auto &kv : binding.items)
        if (kv.second == slot) tokens_.push_back(kv.first);
      bool ok = tokens_.size() == 1 && tokens_[0].isList() && tokens_[0].size() == 3 && tokens_[0][0] == V("child") &&
                tokens_[0][2] == recIdx[1] && recIdx[0] == row[1];
      if (ok) {
        const auto *b = binding.find(tokens_[0][1]);
        ok = b && *b == V(hw(storage.at(0), 1));
      }
      need(ok, "owned member declaration differs from the source member");
    }

    Object result{{"source_sha256", sha(data)}, {"graph_sha256", sha(graph)},
                  {"feasible_source_paths", static_cast<int64_t>(paths.size())},
                  {"descriptor_formals", static_cast<int64_t>(formals.size())}};
    if (provider && !borrowing)
      result["consumed_record"] = Object{{"container", entry.typeName}, {"first_member", KS(*entry.spec, "first_member")},
                                         {"record_bytes", entry.size}, {"alignment", *K(*entry.spec, "alignment").getAsInteger()},
                                         {"nullable_child", truthyKey(*entry.spec, "nullable")}};
    if (borrowing) {
      result["borrowed_record"] = Object{{"container", entry.typeName},
                                         {"record_bytes", entry.size}, {"alignment", *K(*entry.spec, "alignment").getAsInteger()},
                                         {"nullable_child", truthyKey(*entry.spec, "nullable")},
                                         {"mode", KS(*entry.spec, "mode")}};
      auto &br = *result["borrowed_record"].getAsObject();
      if (entry.direct) {
        br["designation"] = "direct";
        br["const_receiver"] = entry.constReceiver;
      } else
        br["first_member"] = KS(*entry.spec, "first_member");
    }
    if (borrowing && !entry.footprints.empty())  // E2: the checked member-write footprints
      (*result.getObject("borrowed_record"))["member_writes"] = llvm::json::Array(entry.footprints);
    if (factory) {
      std::vector<std::pair<std::string, V>> sortedDesignators;
      for (const auto &kv : designators.items) sortedDesignators.push_back({kv.first.s, kv.second});
      std::sort(sortedDesignators.begin(), sortedDesignators.end(), [](auto &x, auto &y) { return x.first < y.first; });
      Object d;
      for (const auto &kv : sortedDesignators) d[kv.first] = toJson(kv.second);
      std::set<std::string> qs;
      for (const auto &q : entry.queries) qs.insert(q.second);
      Array queries;
      for (const auto &q : qs) queries.push_back(q);
      result["exported_record"] = Object{{"container", entry.typeName}, {"first_member", KS(*entry.spec, "first_member")},
                                         {"record_bytes", entry.size}, {"alignment", *K(*entry.spec, "alignment").getAsInteger()},
                                         {"designators", std::move(d)}, {"queries", std::move(queries)}};
    }
    std::string checked;
    if (provider)
      checked += std::string(downcasts.size() ? "downcast to the container's first member, "
                             : !entry.path.empty() ? "the receiver reached by its access path, read only, "
                                                   : "the receiver formal only discarded or unused, ") +
                 "entry declarations against the contract and layout, ";
    if (factory)
      checked += "first-member result, exit declarations against the contract and layout, discarded formals, "
                 "the converted input, descriptor query purity and outcomes, size_t locals, comparisons and "
                 "their outcomes, value-sized acquisitions, value and function member stores, ";
    checked += "acquisition outcomes, descriptor copies and writes, sized acquisitions and releases, "
               "released base displacement, null tests and literal results";
    if (!typedTags.empty())
      checked += ", typed record layout, declared alignment premise, member stores, loads and pointer tests, "
                 "descriptor member stores and reads, and the allocator operands that use them";
    if (ownedRows.size())
      checked += ", owned members: acquisition destinations, installation, extraction, null assignment, "
                 "null tests and releases through the member";
    if (!entry.predicate.empty())
      checked = "direct shared receiver, configured predicate field identities, offsets, representations, conversions, short-circuit paths and literal returns, both field outcomes checked";
    result["checked"] = checked;
    if (!confirmed.empty()) {
      std::sort(confirmed.begin(), confirmed.end());
      Object c;
      for (const auto &kv : confirmed) c[kv.first] = kv.second;
      result["sizeof_extents"] = std::move(c);
    }
    resultJson = Value(Object(result));
    outcome.result = Value(std::move(result));
  } catch (const Explicit &e) {
    outcome.refusal = Refusal{e.message, false};
  } catch (const Structural &) {
    outcome.refusal = Refusal{"structural", true};
  } catch (const MoreChoices &) {
    outcome.refusal = Refusal{"structural", true};
  }
  if (trace) {
    (*trace)["needs"] = std::move(needs);
    (*trace)["paths"] = std::move(pathsTrace);
    Array b;
    for (const auto &kv : bindingTrace) b.push_back(Array{toJson(kv.first, &names), toJson(kv.second, &names)});
    (*trace)["binding"] = std::move(b);
    (*trace)["result"] = outcome.result ? Value(Object(*outcome.result->getAsObject())) : Value(nullptr);
    (*trace)["refused"] = outcome.refusal ? Value(outcome.refusal->message) : Value(nullptr);
  }
  return outcome;
}

// ------------------------------------------------- composition binding

// `closure` (L1, closure_correspondence.check): a factory or borrowed-record producer, a borrowed-record or
// consumed-record consumer, each receiver by its declared formal, and the consumer's premised scalars bound
// to their declarations. Without it, the composition binding exactly as before.
Outcome Session::Impl::composition(const Object &pRow, const std::string &pGraph, const Object &cRow,
                                   const std::string &cGraph, const Array &contracts, bool closure) {
  Outcome outcome;
  auto need = [&](bool test, const std::string &message) {
    if (!test) refuse(message);
  };
  try {
    const Value pRowV = Object(pRow), cRowV = Object(cRow);
    const auto &pSpec = K(pRowV, "parameter");
    const auto &cSpec = K(cRowV, "parameter");
    const bool exported = is(pRowV, "effect", "exported_record");
    if (closure)
      need((exported || is(pRowV, "effect", "borrowed_record")) &&
               (is(cRowV, "effect", "borrowed_record") || is(cRowV, "effect", "consumed_record")),
           "closure requires an exported-record or borrowed-record producer and a borrowed-record or consumed-record "
           "consumer");
    else
      need(exported && is(cRowV, "effect", "consumed_record"),
           "composition requires an exported-record producer and a consumed-record consumer");
    for (const char *key : {"container", "first_member", "descriptor", "owned", "extent"})
      need(K(pSpec, key) == K(cSpec, key), std::string("producer and consumer contracts name different ") + key + " members");
    const auto pa = O(pSpec).getInteger("alignment"), ca = O(cSpec).getInteger("alignment");
    if (!pa || !ca || *ca == 0) structural();
    need(*pa % *ca == 0, closure ? "producer alignment below the consumer premise"
                                 : "producer exit alignment below the consumer premise");
    // One session is one configured translation unit: the same source, compiler
    // configuration and declarations on both sides.
    auto container = [&](const std::string &name) -> std::pair<const Value *, std::string> {
      std::vector<const Value *> named, tagged;
      for (const auto &d : inner(ast)) {
        if (is(d, "kind", "TypedefDecl") && GS(d, "name") == name) named.push_back(&d);
        if (is(d, "kind", "RecordDecl") && is(d, "tagUsed", "struct") && GS(d, "name") == name &&
            truthyKey(d, "completeDefinition"))
          tagged.push_back(&d);
      }
      need(named.size() + tagged.size() == 1, "container " + name + " is not uniquely declared");
      std::string recordId, typeName;
      if (!named.empty()) {
        std::vector<const Value *> targets;
        for (const auto &c : innerOr(*named[0]))
          if (kindOf(c) == "RecordType") targets.push_back(&c);
        if (targets.size() != 1) structural();
        recordId = KS(K(*targets[0], "decl"), "id");
        typeName = name;
      } else {
        recordId = KS(*tagged[0], "id");
        typeName = "struct " + name;
      }
      std::vector<const Value *> records;
      for (const auto &d : inner(ast))
        if (is(d, "kind", "RecordDecl") && GS(d, "id") == recordId && truthyKey(d, "completeDefinition"))
          records.push_back(&d);
      if (records.size() != 1) structural();
      return {records[0], typeName};
    };
    const auto [record, typeName] = container(KS(pSpec, "container"));
    std::vector<const Value *> fields;
    for (const auto &f : innerOr(*record))
      if (is(f, "kind", "FieldDecl")) fields.push_back(&f);
    if (fields.empty()) structural();
    const auto *rd = recordOf(*record);
    const auto &first = *fields[0];
    need(KS(first, "name") == KS(pSpec, "first_member") && offsetOf(rd, typeName, KS(first, "name")) == 0,
         "the first member is not the contract's");
    const auto written = qual(first) + " *";
    const auto plain = GS(K(first, "type"), "desugaredQualType").value_or(qual(first)) + " *";
    auto function = [&](const std::string &name) -> const Value & {
      std::vector<const Value *> fns;
      for (const auto &f : inner(ast))
        if (is(f, "kind", "FunctionDecl") && GS(f, "name") == name) {
          bool body = false;
          for (const auto &c : innerOr(f)) body = body || kindOf(c) == "CompoundStmt";
          if (body) fns.push_back(&f);
        }
      if (fns.size() != 1) structural();
      return *fns[0];
    };
    const auto &pFn = function(KS(pRowV, "function"));
    const auto &cFn = function(KS(cRowV, "function"));
    std::vector<const Value *> cParams;
    for (const auto &x : inner(cFn))
      if (kindOf(x) == "ParmVarDecl") cParams.push_back(&x);
    const auto pType = qual(pFn);
    auto firstPointer = [&](const Value &param) {
      return qual(param) == written || qual(param) == plain ||
             GS(K(param, "type"), "desugaredQualType").value_or(qual(param)) == written ||
             GS(K(param, "type"), "desugaredQualType").value_or(qual(param)) == plain;
    };
    if (!closure)
      need((llvm::StringRef(pType).starts_with(written + "(") || llvm::StringRef(pType).starts_with(plain + "(")) &&
               cParams.size() == 1 && firstPointer(*cParams[0]),
           "the producer's result and the consumer's receiver are not the container's first member");
    else {
      auto receiver = [&](const Value &fn, const Value &spec, const std::string &name) -> const Value & {
        std::vector<const Value *> ps;
        for (const auto &x : inner(fn))
          if (kindOf(x) == "ParmVarDecl") ps.push_back(&x);
        const auto index = O(spec).getInteger("receiver").value_or(0);
        need(0 <= index && static_cast<size_t>(index) < ps.size(),
             name + " has no receiver formal " + std::to_string(index));
        return *ps[static_cast<size_t>(index)];
      };
      const bool pFirst = exported ? (llvm::StringRef(pType).starts_with(written + "(") ||
                                      llvm::StringRef(pType).starts_with(plain + "("))
                                   : firstPointer(receiver(pFn, pSpec, KS(pRowV, "function")));
      const auto &cParam = receiver(cFn, cSpec, KS(cRowV, "function"));
      need(pFirst && firstPointer(cParam),
           "the producer's record and the consumer's receiver are not the container's first member");
    }
    // The descriptor pointer type of the declared acquisition primitive.
    std::string descriptorPointer;
    for (const auto &row : contracts)
      if (is(row, "effect", "allocator_acquire"))
        for (const auto &d : inner(ast))
          if (is(d, "kind", "FunctionDecl") && GS(d, "name") == KS(row, "function")) {
            std::vector<const Value *> ps;
            for (const auto &c : innerOr(d))
              if (kindOf(c) == "ParmVarDecl") ps.push_back(&c);
            const auto index = O(K(row, "parameter")).getInteger("descriptor");
            if (index && *index >= 0 && static_cast<size_t>(*index) < ps.size()) descriptorPointer = qual(*ps[static_cast<size_t>(*index)]);
          }
    std::map<std::string, std::string> byName;
    for (const auto *f : fields) byName[KS(*f, "name")] = KS(*f, "id");
    VSet ownedIds;
    ownedIds.add(V(byName[KS(pSpec, "owned")]));
    const auto pLayout = containerLayout(*record, typeName, {descriptorPointer}, ownedIds, !closure || exported);
    const auto cLayout = containerLayout(*record, typeName, {descriptorPointer}, ownedIds, false);
    auto headersOf = [](const std::string &graph) {
      std::map<std::string, std::vector<std::vector<std::string>>> out;
      if (!std::all_of(graph.begin(), graph.end(), [](char c) { return static_cast<unsigned char>(c) < 0x80; }))
        refuse("graph text outside the configured alphabet");
      const auto lines = splitlines(graph);
      static const std::set<std::string> wanted{"exit_record", "exit_descriptor", "exit_child", "owned_extent",
                                                "owned_field", "entry_record", "entry_descriptor", "entry_child",
                                                "entry_scalar"};
      for (auto l : lines) {
        auto w = words(l);
        if (!w.empty() && wanted.count(w[0])) out[w[0]].push_back(std::vector<std::string>(w.begin() + 1, w.end()));
      }
      return out;
    };
    auto ph = headersOf(pGraph), ch = headersOf(cGraph);
    auto first0 = [&](auto &m, const char *k) -> const std::vector<std::string> & {
      if (m[k].empty() || m[k][0].empty()) structural();
      return m[k][0];
    };
    const bool pExit = !closure || exported;
    const auto pDesc = pyintStr(first0(ph, pExit ? "exit_descriptor" : "entry_descriptor")[0]);
    const auto &pChildRow = first0(ph, pExit ? "exit_child" : "entry_child");
    if (pExit ? pChildRow.size() != 2 : pChildRow.size() < 2) structural();
    const auto cDesc = pyintStr(first0(ch, "entry_descriptor")[0]);
    const auto &cChildRow = first0(ch, "entry_child");
    if (cChildRow.size() < 2) structural();
    auto ownedOrdinal = [&](auto &m, const std::string &child) -> int64_t {
      for (const auto &row : m["owned_field"])
        if (!row.empty() && row[0] == child) {
          if (row.size() < 3) structural();
          return pyintStr(row[2]);
        }
      return -1;
    };
    struct Item {
      const char *label;
      int64_t p, c;
    };
    for (const auto &item : {Item{"descriptor", pDesc, cDesc},
                             Item{"extent", pyintStr(pChildRow[1]), pyintStr(cChildRow[1])},
                             Item{"owned", ownedOrdinal(ph, pChildRow[0]), ownedOrdinal(ch, cChildRow[0])}}) {
      const auto member = KS(pSpec, item.label);
      need(0 <= item.p && item.p < static_cast<int64_t>(pLayout.ids.size()) &&
               pLayout.ids[static_cast<size_t>(item.p)] == V(byName[member]),
           std::string("the producer graph's ") + item.label + " ordinal is not member " + member);
      need(0 <= item.c && item.c < static_cast<int64_t>(cLayout.ids.size()) &&
               cLayout.ids[static_cast<size_t>(item.c)] == V(byName[member]),
           std::string("the consumer graph's ") + item.label + " ordinal is not member " + member);
    }
    Object result{{"container", KS(pSpec, "container")}, {"same_translation_unit", true},
                  {"first_member", KS(first, "name")},
                  {"members", Object{{"descriptor", KS(pSpec, "descriptor")}, {"owned", KS(pSpec, "owned")},
                                     {"extent", KS(pSpec, "extent")}}},
                  {"producer_alignment", *pa}, {"consumer_alignment", *ca}};
    if (closure) {
      // The consumer's premised scalars: its graph's ordinals, in contract order, designate them, and each is
      // modeled in the producer's layout.
      std::vector<std::string> scalars;
      if (const auto *list = O(cSpec).getArray("scalars"))
        for (const auto &x : *list) scalars.push_back(x.getAsString().value_or("").str());
      const auto &cScalars = ch["entry_scalar"];
      need(cScalars.size() == scalars.size(), "the consumer graph's entry scalars are not the contract's");
      Array names;
      for (size_t k = 0; k < scalars.size(); ++k) {
        const auto &name = scalars[k];
        need(byName.count(name) > 0, "premised scalar " + name + " is not a member of the container");
        if (cScalars[k].empty()) structural();
        const auto o = pyintStr(cScalars[k][0]);
        need(0 <= o && o < static_cast<int64_t>(cLayout.ids.size()) && cLayout.ids[static_cast<size_t>(o)] == V(byName[name]),
             "the consumer graph's scalar ordinal is not member " + name);
        bool modeled = false;
        for (size_t i = 0; i < pLayout.ids.size(); ++i) modeled = modeled || pLayout.ids[i] == V(byName[name]);
        need(modeled, "premised scalar " + name + " is not modeled in the producer's layout");
        names.push_back(name);
      }
      std::set<std::string> named;
      if (const auto *list = O(cSpec).getArray("relations"))
        for (const auto &r : *list) {
          const auto *o = r.getAsObject();
          const auto *le = o ? o->getArray("le") : nullptr;
          if (!le) structural();
          for (const auto &m : *le) named.insert(m.getAsString().value_or("").str());
          if (const auto x = o->getString("if_positive")) named.insert(x->str());
        }
      if (const auto init = O(cSpec).getString("initialized")) named.insert(init->str());
      for (const auto &n : named)
        need(std::find(scalars.begin(), scalars.end(), n) != scalars.end(),
             "a relation or the initialized prefix names a member that is not a premised scalar");
      result["scalars"] = std::move(names);
      result["producer_effect"] = KS(pRowV, "effect");
      result["consumer_effect"] = KS(cRowV, "effect");
    }
    outcome.result = Value(std::move(result));
  } catch (const Explicit &e) {
    outcome.refusal = Refusal{e.message, false};
  } catch (const Structural &) {
    outcome.refusal = Refusal{"structural", true};
  }
  return outcome;
}

// L3d (entry_premises.path_rows): (key, text) of the imported-interface provenance (E12) and of the access path's
// premises: one row per dereference (P0..Pn+1), and the separate identity, non-interference and temporal rows.
std::vector<std::pair<std::string, std::string>> pathRows(const Object &e, const std::string &formal) {
  std::vector<std::pair<std::string, std::string>> rows;
  const auto *iface = e.getObject("interface");
  if (const auto factory = iface ? iface->getString("factory") : std::nullopt) {
    const std::string f = factory->str();
    rows.push_back({"E12 factory=" + f,
                    "E12 interface provenance: the interface of E11 is the one the factory " + f + " exported for R's "
                    "lifetime, imported as a premise; neither that export nor the binding of a slot to its provider is "
                    "established here (see the bound providers)"});
  }
  const auto *path = e.getObject("path");
  const auto *steps = path ? path->getArray("steps") : nullptr;
  if (!steps) return rows;
  rows.push_back({"P0 root", "P0 path root: formal " + formal + " is non-null and designates a live, readable object of "
                             "its declared type throughout the call; a trusted caller premise, not established here"});
  size_t k = 0;
  for (const auto &step : *steps) {
    ++k;
    const auto *o = step.getAsObject();
    // E2: a member reached through embedded struct members is spelled with its path (`req.body_reader`)
    std::string m;
    if (const auto *w = o ? o->getArray("within") : nullptr)
      for (const auto &n : *w) if (const auto s = n.getAsString()) m += s->str() + ".";
    m += o && o->getString("member") ? o->getString("member")->str() : std::string();
    const auto d = o ? o->getString("designates") : std::nullopt;
    const auto a = o ? o->getString("accessor") : std::nullopt;  // S1-B
    rows.push_back({"P" + std::to_string(k) + " member=" + m + (d ? " designates=" + d->str() : std::string()) +
                        (a ? " accessor=" + a->str() : std::string()),
                    "P" + std::to_string(k) + " path step: the object the previous step designates has member " + m +
                        ", initialized and readable at entry and written by no one during the call (stable); its value "
                        "designates a live, readable " +
                        (d ? d->str() + " object: the contract's explicit designation of the void * value, not inferred "
                                        "from the conversion"
                           : std::string("object of the member's declared pointee type")) +
                        "; a trusted premise, not established here" +
                        (a ? " (read through " + a->str() + ", whose body both checkers establish is exactly this "
                             "member's load cast to " + (d ? d->str() : std::string()) +
                             " *: the expansion is checked, the designation stays the premise)"
                           : std::string())});
  }
  const bool nullable = path->getBoolean("nullable").value_or(false);
  const auto n = std::to_string(steps->size() + 1);
  rows.push_back({"P" + n + " receiver nullable=" + (nullable ? "1" : "0"),
                  "P" + n + " receiver: the last step's value is " + (nullable ? "either null or " : "") +
                      "the address of R's first member, R the record of E1" +
                      (nullable ? "; the null alternative premises nothing and establishes nothing: the actual null test "
                                  "selects it, and no dereference or dispatch is admitted on it"
                                : "")});
  // S1-C (entry_premises): a null entry condition is its own trusted premise (a non-null one is P1's).
  if (const auto *cond = e.getObject("condition"); cond && cond->getBoolean("null").value_or(false)) {
    const std::string m = cond->getString("member")->str(), d = cond->getString("designates")->str(),
                      a = cond->getString("accessor")->str();
    rows.push_back({"Q1 condition member=" + m + " designates=" + d + " accessor=" + a + " null=1",
                    "Q1 entry condition: formal " + formal + "'s member " + m +
                        " is null at entry and written by no one during the call (stable), so its read through " + a +
                        " (whose body both checkers establish is exactly that member's load cast to " + d +
                        " *) is null; a trusted premise selecting this entry alternative, not established here. Under "
                        "it the source's test of that value is decided and only the selected branch is analysed; "
                        "nothing is claimed for executions where it fails"});
  }
  // E2 (entry_premises): each declared member write of a path object: its writability and its separation from R,
  // R's child and every other object are premised; its disjointness from the same object's path member is checked.
  const auto *accesses = e.getArray("accesses");
  bool anyWrite = false;
  if (accesses)
    for (const auto &a : *accesses) {
      const auto &x = *a.getAsObject();
      if (x.getString("access") != llvm::StringRef("write")) continue;  // S2: reads premise nothing new
      anyWrite = true;
      auto dotted = [](const Object &o) {
        std::string out;
        if (const auto *w = o.getArray("within"))
          for (const auto &n : *w) out += n.getAsString()->str() + ".";
        return out + o.getString("member")->str();
      };
      const auto level = *x.getInteger("level");
      const std::string m = dotted(x), held = dotted(*(*steps)[static_cast<size_t>(level)].getAsObject());
      const std::string L = std::to_string(level);
      const std::string obj = level == 0 ? "formal " + formal : "the object step P" + L + " designates";
      rows.push_back({"W" + L + " write=" + m,
                      "W" + L + " member write: the object " + obj + " designates is writable at member " + m +
                          " during the call, and that member's bytes lie outside R, R's owned child and every other "
                          "object the path reaches; a trusted caller premise, not established here (only the bytes' "
                          "disjointness from " + held + " in the same object is checked, from the configured layout)"});
    }
  if (const auto *imports = e.getArray("imports"))  // S2 (entry_premises): each imported read-only call
    for (const auto &c : *imports) {
      const auto &x = *c.getAsObject();
      const auto level = *x.getInteger("argument");
      const std::string L = std::to_string(level), f = x.getString("function")->str();
      rows.push_back({"C" + L + " import=" + f,
                      "C" + L + " imported call: " + f + ", called with the object " +
                          (level == 0 ? "formal " + formal : "step P" + L) +
                          " designates, is a trusted imported contract, not verified: it preserves every tracked "
                          "object, its lifetime, permission and loans, the access path's storage and the interface "
                          "bindings, writes nothing the caller observes, and returns an unconstrained int, used only "
                          "in a condition; a trusted premise, not established here"});
    }
  rows.push_back({"I1 identity",
                  "I1 receiver identity: every read of the path in the call reads the same storage with no intervening "
                  "write " + std::string(anyWrite ? "to that storage " : "") +
                  "in the function (checked in the source by both correspondence checkers) and, by the stability "
                  "of P1-P" + std::to_string(steps->size()) +
                      ", yields the same value; structural equality of the expressions alone is not relied on"});
  rows.push_back({"N1 interference",
                  "N1 non-interference: no other agent reads or writes R, its owned child or any object on the access "
                  "path during the call; a trusted premise, separate from E3's permission and from T1"});
  rows.push_back({"T1 temporal",
                  "T1 temporal authority: R is not destroyed, and its interface not replaced, before the call returns; "
                  "the lifecycle that installs and clears the receiver is premised, not established; a trusted premise, "
                  "separate from E3 and N1"});
  return rows;
}

Premises Session::premises(const std::string &function, const std::vector<std::string> &trust, const Object &entry,
                          int64_t recordBytes) {
  // formals = names of the selected definition's parameters (check.py:432-437)
  std::vector<std::string> formals;
  try {
    for (const auto &d : inner(impl->ast))
      if (is(d, "kind", "FunctionDecl") && GS(d, "name") == function) {
        bool body = false;
        for (const auto &c : innerOr(d)) body = body || kindOf(c) == "CompoundStmt";
        if (!body) continue;
        for (const auto &p : innerOr(d))
          if (kindOf(p) == "ParmVarDecl") formals.push_back(GS(p, "name").value_or("None"));
      }
  } catch (const Structural &) {
    return Premises{{}, std::string("structural")};
  }
  const auto *declaredInputs = entry.getArray("inputs");
  const auto *declaredValues = entry.getArray("values");  // E2: value formals
  if (formals.size() != 1 + (declaredInputs ? declaredInputs->size() : 0) + (declaredValues ? declaredValues->size() : 0))
    return Premises{{}, std::string("consumed-record provider needs exactly one named formal")};
  Object e = entry;
  e.erase("receiver");
  if (e.getString("designation") == llvm::StringRef("direct")) {
    // DC2: the source-checked const qualification of the direct receiver (the correspondence record's).
    bool isConst = false;
    try {
      for (const auto &d : inner(impl->ast))
        if (is(d, "kind", "FunctionDecl") && GS(d, "name") == function)
          for (const auto &c : innerOr(d))
            if (kindOf(c) == "ParmVarDecl") {
              isConst = llvm::StringRef(qual(c)).starts_with("const ");
              break;
            }
    } catch (const Structural &) {
      return Premises{{}, std::string("structural")};
    }
    e["const_receiver"] = isConst;
  }
  return entryPremises(trust, function, formals[0], e, recordBytes);
}

Outcome compositionBinding(Session &session, const Object &producerRow, const std::string &producerGraph,
                           const Object &consumerRow, const std::string &consumerGraph, const Array &contracts) {
  return session.impl->composition(producerRow, producerGraph, consumerRow, consumerGraph, contracts);
}
Outcome closureBinding(Session &session, const Object &producerRow, const std::string &producerGraph,
                       const Object &consumerRow, const std::string &consumerGraph, const Array &contracts) {
  return session.impl->composition(producerRow, producerGraph, consumerRow, consumerGraph, contracts, true);
}

// ------------------------------------------------------------ public API

Session::Session(clang::ASTContext &ctx, std::string source, const clang::Preprocessor *pp)
    : impl(std::make_unique<Impl>(ctx, std::move(source), pp)) {}
Session::~Session() = default;
Outcome Session::check(const std::string &function, const std::string &graph, const Array &contracts,
                       const std::string &sourceSha, Object *trace, const Array *binding) {
  return impl->check(function, graph, contracts, sourceSha, trace, binding);
}

// entry_premises.keys / render / missing / validate
Premises entryPremises(const std::vector<std::string> &trust, const std::string &function, const std::string &formal,
                       const Object &e, int64_t recordBytes) {
  Premises out;
  auto s = [&](const char *k) { return e.getString(k).value_or("").str(); };
  const auto alignment = std::to_string(e.getInteger("alignment").value_or(0));
  const bool nullable = e.getBoolean("nullable").value_or(false);
  const std::string prefix = "crust.entry.";
  const std::string head = function + "." + formal + "=" + prefix;
  const bool direct = s("designation") == "direct";  // DC1/DC2: E1d, E2d, E4d
  const bool constReceiver = e.getBoolean("const_receiver").value_or(false);
  std::set<std::string> expected{
      head + (direct ? "E1d" : "E1") + " record=" + s("container") + " extent=" + std::to_string(recordBytes) +
          " alignment=" + alignment,
      head + (direct ? std::string("E2d receiver=direct") + (constReceiver ? " const" : "") :
                       "E2 first_member=" + s("first_member")),
      head + (s("mode").empty() ? std::string("E3 transfer") : "E3 loan mode=" + s("mode")),
      head + (direct ? "E4d" : "E4") + " descriptor=" + s("descriptor"),
      head + "E5 owned=" + s("owned") + " nullable=" + (nullable ? "1" : "0"),
      head + "E6 owned=" + s("owned") + " extent=" + s("extent"), head + "E7 loans=none"};
  // E8 and E9 (M2b): symbolic scalar entry values and declared relations.
  std::vector<std::string> scalars;
  if (const auto *list = e.getArray("scalars"))
    for (const auto &x : *list) scalars.push_back(x.getAsString().value_or("").str());
  struct Rel { std::string a, b, x; };
  std::vector<Rel> relations;
  if (const auto *list = e.getArray("relations"))
    for (const auto &r : *list) {
      const auto *o = r.getAsObject();
      const auto *le = o ? o->getArray("le") : nullptr;
      if (!le || le->size() != 2) return Premises{{}, std::string("structural")};
      relations.push_back({(*le)[0].getAsString().value_or("").str(), (*le)[1].getAsString().value_or("").str(),
                           o->getString("if_positive").value_or("").str()});
    }
  const auto relationKey = [](const Rel &r) { return (r.x.empty() ? std::string() : r.x + ">0=>") + r.a + "<=" + r.b; };
  if (!scalars.empty()) {
    std::string names;
    for (const auto &n : scalars) names += (names.empty() ? "" : ",") + n;
    expected.insert(head + "E8 scalars=" + names);
  }
  for (const auto &r : relations) expected.insert(head + "E9 " + relationKey(r));
  const std::string initialized = e.getString("initialized").value_or("").str();  // M4: E10
  if (!initialized.empty()) expected.insert(head + "E10 initialized=" + initialized);
  // L3c: E11, the receiver's premised interface, slots by name.
  std::vector<std::pair<std::string, int64_t>> slots;
  if (const auto *iface = e.getObject("interface"))
    if (const auto *map = iface->getObject("slots"))
      for (const auto &kv : *map) slots.emplace_back(kv.first.str(), kv.second.getAsInteger().value_or(-1));
  std::sort(slots.begin(), slots.end());
  if (!slots.empty()) {
    std::string key;
    for (const auto &[name, id] : slots) key += (key.empty() ? "" : ",") + name + ":" + std::to_string(id);
    expected.insert(head + "E11 interface=" + key);
  }
  for (const auto &[key, text] : pathRows(e, formal)) expected.insert(head + key);  // L3d
  const auto predicate = s("predicate");
  if (!predicate.empty()) expected.insert(head + "E13 predicate=" + predicate);
  std::set<std::string> reported;
  for (const auto &t : trust)
    if (t.find("=" + prefix) != std::string::npos) reported.insert(t);
  if (reported != expected) {
    auto list = [](const std::vector<std::string> &v) {
      std::string o = "[";
      for (size_t k = 0; k < v.size(); ++k) o += (k ? ", '" : "'") + v[k] + "'";
      return o + "]";
    };
    std::vector<std::string> missing, unexpected;
    std::set_difference(expected.begin(), expected.end(), reported.begin(), reported.end(), std::back_inserter(missing));
    std::set_difference(reported.begin(), reported.end(), expected.begin(), expected.end(), std::back_inserter(unexpected));
    out.refusal = "entry trust inventory differs from the contract's entry premises: missing " + list(missing) +
                  ", unexpected " + list(unexpected);
    return out;
  }
  const auto t = s("container"), f = formal, r = std::string("R->");
  const auto child = r + s("owned");
  const std::string e5 = nullable
      ? child + " is either null, owning nothing, or a live allocation C owned by R through that member, captured from I with captured extent K > 0 (both states verified)"
      : child + " is a live allocation C owned by R through that member, captured from I with captured extent K > 0";
  const std::string loanGiven = direct
      ? "; at every normal return R is given back in its entry lifetime (its identity; no allocation of R is claimed) with "
        "E1d and E4d-E6 re-established, checked at every return on the actual exit state; no other place owns R or its "
        "child, and none holds an outstanding loan of either"
      : "; at every normal return R is given back in its entry lifetime with E1 and E4-E6 re-established, checked at every "
        "return on the actual exit state; no other place owns R or its child, and none holds an outstanding loan of either";
  const std::string loanPermission = s("mode") == "shared"
      ? std::string("the call may read R and its child, and writes, releases, moves or replaces none of them (every cell "
                    "of R is unchanged at every return)")
      : std::string("the call may write R's members and its child within the admitted record operations");
  std::vector<std::string> lines;
  if (direct) {
    const std::string constText = constReceiver
        ? "; " + f + " is declared const " + t + " *: a shared loan only, and const premises no ownership, deep "
          "immutability or absence of interference"
        : std::string();
    lines = {
        head + "E1d record " + t + ": R designates storage holding exactly one complete " + t + " object, live for the "
            "whole call, of " + std::to_string(recordBytes) + " bytes (sizeof(" + t + ")); its layout is the configured, "
            "source-checked one; it is aligned to at least " + alignment + " bytes; R is not premised to be an "
            "allocation: no allocation identity, allocator instance or whole-allocation claim is made for R, which may "
            "reside in stack, static, embedded or heap storage (the model's root allocation evidence is unobservable: "
            "DirectRecord.lean) (an entry precondition, not established by any cast and not an allocator guarantee)",
        head + "E2d receiver: " + f + " is non-null and is R itself (direct designation: its declared type is a pointer to " +
            t + ", checked against the source); no projection, cast or other use than member access; " + f +
            " designates one resource R with one owner" + constText,
        head + "E3 loan (" + s("mode") + "): the caller lends R and every child R owns for the call and keeps their "
            "ownership; " + loanPermission + loanGiven,
        head + "E4d descriptor: " + r + s("descriptor") + " is initialized and references descriptor storage D that stays "
            "valid, live and unmodified by other agents during the call and designates allocator instance I; R's child "
            "was captured from I, and R's own storage provenance is not premised; the child's captured provenance is "
            "fixed by this premise, independently of later contents of " + r + s("descriptor"),
        head + "E5 owned child: " + e5,
        head + "E6 extent: when C exists, " + r + s("extent") + " holds K; the relation names this member of this "
            "record lifetime and this child's identity; any write to " + r + s("extent") + ", and any move, release "
            "or replacement of C or R, ends it; " + r + s("extent") + " keeps one authoritative representation, its typed cell",
        head + "E7 permissions: no outstanding loan or view of R or its child at entry"};
  } else
  lines = {
      head + "E1 record " + t + ": R is a live allocation holding exactly one complete " + t + " object; the record is the "
          "whole allocation, with captured extent " + std::to_string(recordBytes) + " bytes (sizeof(" + t + ")); its layout is the "
          "configured, source-checked one; its base is aligned to at least " + alignment + " bytes "
          "(an entry precondition, not established by any cast and not an allocator guarantee)",
      head + "E2 receiver: " + f + " is non-null and equals &R->" + s("first_member") + " (the first member, at offset 0, "
          "checked against the source); the object at " + f + " is that member of the live R of E1 (premised; "
          "offset 0 alone does not establish it); " + f + " and the downcast pointer designate one resource R "
          "with one owner",
      head + (s("mode").empty()
                  ? std::string("E3 ownership: the caller transfers R and every child R owns to the call, and all are "
                                "discharged at every normal exit; no other place owns R or its child, and none holds an "
                                "outstanding loan of either")
                  : "E3 loan (" + s("mode") + "): the caller lends R and every child R owns for the call and keeps their "
                    "ownership; " +
                        (s("mode") == "shared"
                             ? std::string("the call may read R and its child, and writes, releases, moves or replaces "
                                           "none of them (every cell of R is unchanged at every return)")
                             : std::string("the call may write R's members and its child within the admitted record "
                                           "operations")) +
                        "; at every normal return R is given back in its entry lifetime with E1 and E4-E6 "
                        "re-established, checked at every return on the actual exit state; no other place owns R or "
                        "its child, and none holds an outstanding loan of either"),
      head + "E4 descriptor: " + r + s("descriptor") + " is initialized and references descriptor storage D that "
          "stays valid, live and unmodified by other agents during the call and designates allocator "
          "instance I; R and its child were captured from I; their captured provenance is fixed by this "
          "premise, independently of later contents of " + r + s("descriptor"),
      head + "E5 owned child: " + e5,
      head + "E6 extent: when C exists, " + r + s("extent") + " holds K; the relation names this member of this "
          "record lifetime and this child's identity; any write to " + r + s("extent") + ", and any move, release "
          "or replacement of C or R, ends it; " + r + s("extent") + " keeps one authoritative representation, its typed cell",
      head + "E7 permissions: no outstanding loan or view of R or its child at entry"};
  const bool extentScalar = std::find(scalars.begin(), scalars.end(), s("extent")) != scalars.end();
  if (!scalars.empty()) {
    std::string members;
    for (const auto &n : scalars) members += (members.empty() ? "R->" : ", R->") + n;
    lines.push_back(head + "E8 scalars: " + members + " are initialized at entry; each holds a value of type size_t, an "
                    "entry symbol of its own, independent of every other unless a relation (E9) states otherwise" +
                    (extentScalar ? "; R->" + s("extent") + "'s entry symbol is the child's captured extent K of E6 (one "
                                    "symbol, by the extent relation; when the child is null it is only a size_t value)"
                                  : std::string()) +
                    "; no other member is initialized by this premise");
  }
  for (const auto &r : relations)
    lines.push_back(head + "E9 relation: at entry, " +
                    (r.x.empty() ? "R->" + r.a + " <= R->" + r.b : "if R->" + r.x + " > 0 then R->" + r.a + " <= R->" + r.b) +
                    "; a trusted entry premise about the entry values, not established here and not an exit "
                    "guarantee; it says nothing of later contents of these members");
  if (!initialized.empty())
    lines.push_back(head + "E10 initialized prefix: at entry, when C exists, the first R->" + initialized +
                    " bytes of C are initialized (R->" + initialized + "'s entry value); a trusted entry premise, not "
                    "established here; at every normal return the same bound over the current values is an exit "
                    "obligation, checked (see the guarantees)");
  if (!slots.empty()) {
    std::string text;
    for (const auto &[name, id] : slots) text += (text.empty() ? "" : ", ") + std::string("slot ") + name + " bound to provider " + std::to_string(id);
    lines.push_back(head + "E11 interface: R->" + s("first_member") + "'s function-pointer table carries the interface (" +
                    text + "); a trusted entry premise (the factory's established binding, carried by contract closure, "
                    "or imported), not established here; it grants no ownership, loan or dispatch authority, which E3 "
                    "and each call's admission state separately");
  }
  for (const auto &[key, text] : pathRows(e, formal)) lines.push_back(head + text);  // L3d
  // entry_premises.missing: every element the frozen contract requires is stated.
  {
    std::map<std::string, std::string> fill{{"container", s("container")}, {"first_member", s("first_member")},
                                            {"descriptor", s("descriptor")}, {"owned", s("owned")},
                                            {"extent", s("extent")}, {"alignment", alignment},
                                            {"bytes", std::to_string(recordBytes)}};
    auto format = [&](std::string w) {
      for (const auto &[k, v] : fill)
        for (size_t at; (at = w.find("{" + k + "}")) != std::string::npos;) w.replace(at, k.size() + 2, v);
      return w;
    };
    static const std::vector<std::pair<std::string, std::vector<std::string>>> required{
        {"E1", {"live allocation", "complete {container} object", "whole allocation", "captured extent {bytes} bytes",
                "configured, source-checked", "aligned to at least {alignment} bytes", "not established by any cast",
                "not an allocator guarantee"}},
        {"E2", {"non-null", "&R->{first_member}", "offset 0", "checked against the source", "premised",
                "one resource R with one owner"}},
        {"E3", {"transfers R and every child", "discharged at every normal exit", "no other place owns",
                "outstanding loan"}},
        {"E4", {"R->{descriptor}", "unmodified by other agents", "designates allocator instance I", "captured from I",
                "independently of later contents of R->{descriptor}"}},
        {"E5", {"R->{owned}", "owned by R through that member", "captured from I", "K > 0"}},
        {"E6", {"R->{extent} holds K", "this member", "this child's identity", "any write to R->{extent}",
                "move, release or replacement of C or R", "one authoritative representation"}},
        {"E7", {"no outstanding loan or view of R or its child at entry"}}};
    if (!predicate.empty()) {
      lines.push_back(head + "E13 conditional field reads require valid initialized representations, read permission and no interference for the call. Offsets are configured bytes. nz, zero, eq0 and ne0 use signed int32. eq and ne use unsigned enum32. No Boolean or enumerator restriction. Predicate " + predicate);
      if (llvm::StringRef(predicate).starts_with("all,live,"))
        for (auto &l : lines) {
          const std::string old = "other use than member access";
          auto at = l.find(old);
          if (at != std::string::npos) l.replace(at,old.size(),"other use than a null test and member access");
          l += " [live receiver only, null requires no record or child and returns 0]";
        }
    }
    std::map<std::string, std::string> byPremise;
    for (const auto &l : lines) {
      const auto at = l.find(prefix);
      if (at == std::string::npos) continue;
      const auto rest = l.substr(at + prefix.size());
      const auto premise = rest.substr(0, rest.find(' '));
      byPremise[premise] += (byPremise[premise].empty() ? "" : " ") + l;
    }
    std::vector<std::string> gaps;
    auto requiredAll = required;
    if (!predicate.empty()) {
      std::vector<std::string> words{predicate,"valid initialized","read permission","no interference"};
      if (llvm::StringRef(predicate).starts_with("all,live,")) words.push_back("live receiver only");
      requiredAll.push_back({"E13",words});
    }
    if (direct) {  // entry_premises.DIRECT_REQUIRED
      requiredAll.erase(std::remove_if(requiredAll.begin(), requiredAll.end(), [](const auto &x) {
        return x.first == "E1" || x.first == "E2" || x.first == "E4"; }), requiredAll.end());
      requiredAll.push_back({"E1d", {"complete {container} object", "{bytes} bytes", "configured, source-checked",
                                     "aligned to at least {alignment} bytes", "not premised to be an allocation",
                                     "no allocation identity, allocator instance or whole-allocation claim",
                                     "stack, static, embedded or heap", "not established by any cast",
                                     "not an allocator guarantee"}});
      std::vector<std::string> e2d{"non-null", "is R itself", "pointer to {container}", "checked against the source",
                                   "one resource R with one owner"};
      if (constReceiver)
        e2d.insert(e2d.end(), {"shared loan only", "premises no ownership, deep immutability or absence of interference"});
      requiredAll.push_back({"E2d", e2d});
      requiredAll.push_back({"E4d", {"R->{descriptor}", "unmodified by other agents", "designates allocator instance I",
                                     "child was captured from I", "own storage provenance is not premised",
                                     "independently of later contents of R->{descriptor}"}});
    }
    if (!scalars.empty()) {
      std::vector<std::string> e8{"initialized at entry", "type size_t", "an entry symbol of its own",
                                  "unless a relation (E9) states otherwise"};
      if (extentScalar) e8.push_back("is the child's captured extent K of E6");
      requiredAll.push_back({"E8", e8});
    }
    if (!relations.empty())
      requiredAll.push_back({"E9", {"at entry", "a trusted entry premise", "not an exit guarantee",
                                    "says nothing of later contents"}});
    if (!initialized.empty())
      requiredAll.push_back({"E10", {"at entry", "the first R->" + initialized + " bytes of C are initialized",
                                     "a trusted entry premise", "exit obligation"}});
    for (const auto &[premise, elements] : requiredAll) {
      auto wanted = elements;
      if (premise == "E3" && !s("mode").empty()) {
        wanted = {"lends R and every child", "keeps their ownership", "given back in its entry lifetime",
                  "re-established", "checked at every return", "no other place owns", "outstanding loan"};
        if (s("mode") == "shared")
          wanted.insert(wanted.end(), {"writes, releases, moves or replaces none", "every cell of R is unchanged"});
        if (direct) wanted.insert(wanted.end(), {"no allocation of R is claimed", "E1d and E4d-E6"});
      }
      if (premise == "E5" && nullable) wanted.insert(wanted.end(), {"either null, owning nothing", "both states verified"});
      for (const auto &w : wanted)
        if (byPremise[premise].find(format(w)) == std::string::npos) gaps.push_back(premise + ": " + format(w));
    }
    if (!gaps.empty()) {
      out.refusal = "entry trust inventory omits required elements: " + gaps.front();
      return out;
    }
  }
  std::vector<std::string> rest;
  for (const auto &x : trust)
    if (!reported.count(x)) rest.push_back(x);
  std::sort(rest.begin(), rest.end());
  rest.erase(std::unique(rest.begin(), rest.end()), rest.end());
  out.lines = rest;
  out.lines.insert(out.lines.end(), lines.begin(), lines.end());
  return out;
}

// M4: the declared exit obligations, mechanically checked at every normal return
// (entry_premises.exit_ensures).
std::vector<std::string> exitEnsures(const llvm::json::Object &entry) {
  std::vector<std::string> lines;
  if (const auto *list = entry.getArray("exit_relations"))
    for (const auto &r : *list) {
      const auto *o = r.getAsObject();
      const auto *le = o ? o->getArray("le") : nullptr;
      if (!le || le->size() != 2) continue;
      const auto a = (*le)[0].getAsString().value_or("").str(), b = (*le)[1].getAsString().value_or("").str();
      const auto x = o->getString("if_positive");
      const std::string body = x ? "if R->" + x->str() + " > 0 then R->" + a + " <= R->" + b : "R->" + a + " <= R->" + b;
      lines.push_back("declared exit relation: at every normal return, " + body + ", over the members' current values, "
                      "entailed by the path facts at that return");
    }
  if (const auto m = entry.getString("initialized"))
    lines.push_back("declared initialized prefix: at every normal return, the first R->" + m->str() + " bytes (its "
                    "current value) of the current owned child are initialized, from premise E10 and, across a resize, "
                    "only under the interface's declared content preservation (R5) and up to the replacement's "
                    "requested extent; bytes written during the call count only through a checked copy that extends a "
                    "contiguous prefix (no gap), up to its end");
  if (const auto *list = entry.getArray("accesses"); list && std::any_of(list->begin(), list->end(), [](const auto &a) {
        return a.getAsObject()->getString("access") == llvm::StringRef("write"); })) {
    // E2 (entry_premises.exit_ensures): the declared member writes.
    std::string names;
    for (const auto &a : *list) {
      const auto &x = *a.getAsObject();
      if (x.getString("access") != llvm::StringRef("write")) continue;
      std::string m;
      if (const auto *w = x.getArray("within"))
        for (const auto &n : *w) m += n.getAsString()->str() + ".";
      m += x.getString("member")->str();
      names += (names.empty() ? "" : ", ") + m + " (path level " + std::to_string(*x.getInteger("level")) + ")";
    }
    lines.push_back("declared member writes: the call writes, of the access-path objects, only " + names +
                    ", each with an integer literal or a declared value formal, never through another pointer; each "
                    "member's configured bytes are disjoint from its object's path member (checked), so the path, the "
                    "receiver identity and every interface binding are unaffected; no value of a written member is "
                    "claimed, and no fact depends on one");
  }
  {  // S2 (entry_premises.exit_ensures): unmodelled conditions over declared reads and imported calls.
    std::vector<std::string> parts;
    if (const auto *list = entry.getArray("accesses"))
      for (const auto &a : *list) {
        const auto &x = *a.getAsObject();
        if (x.getString("access") != llvm::StringRef("read")) continue;
        std::string m;
        if (const auto *w = x.getArray("within"))
          for (const auto &n : *w) m += n.getAsString()->str() + ".";
        parts.push_back("the declared read " + m + x.getString("member")->str());
      }
    if (const auto *imports = entry.getArray("imports"))
      for (const auto &c : *imports) parts.push_back("the imported call " + c.getAsObject()->getString("function")->str());
    if (!parts.empty()) {
      std::string joined;
      for (const auto &p : parts) joined += (joined.empty() ? "" : ", ") + p;
      lines.push_back("unmodelled conditions: every condition over " + joined +
                      " is taken either way (both successors are verified); no value of a read or call result is "
                      "claimed, stored or returned, and no fact depends on one");
    }
  }
  return lines;
}

}  // namespace crust::correspondence
