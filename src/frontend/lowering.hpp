#pragma once
#include "../admission/direct_return.hpp"
#include "../kernel/kernel.hpp"
#include "database.hpp"
#include "llvm/Support/FileSystem.h"
#include "headers.hpp"
#include "llvm/Support/SHA256.h"
#include "llvm/ADT/StringExtras.h"
#include "clang/AST/ASTContext.h"
#include "clang/Basic/TargetInfo.h"
#include "clang/Basic/Builtins.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/ASTUnit.h"
#include "clang/Tooling/Tooling.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/VirtualFileSystem.h"
#include <fstream>
#include <map>
#include <set>
#include <sstream>

using namespace clang;
using namespace crust;

namespace crust::frontend {
// Inventory walks file-scope declarations. Reject a contract written anywhere
// that inventory cannot represent, even in an otherwise unverified body.
inline bool designatesVerification(llvm::StringRef effect) {
  return effect == "crust.verified" || effect == "crust.return.interface";
}
struct ReturnPermission { bool shared; bool assumed; };
inline std::optional<ReturnPermission> returnPermission(const FunctionDecl *fn) {
  if (!fn->hasAttrs()) return {};
  bool verified = false, shared = false, exclusive = false;
  for (const auto *attr : fn->getAttrs()) {
    const auto *a = dyn_cast<AnnotateAttr>(attr);
    if (!a) return {};
    const auto mode = a->getAnnotation();
    if (fn->getAttrs().size() == 1) {
      if (mode == "crust.trust.return.shared") return ReturnPermission{true,true};
      if (mode == "crust.trust.return.mut") return ReturnPermission{false,true};
    }
    if (mode == "crust.verified") verified = true;
    else if (mode == "crust.borrow") shared = true;
    else if (mode == "crust.mut") exclusive = true;
    else return {};
  }
  if (fn->getAttrs().size() == 2 && verified && (shared != exclusive))
    return ReturnPermission{shared,false};
  return {};
}
class ContractScope : public RecursiveASTVisitor<ContractScope> {
public:
  bool VisitDecl(Decl *d) {
    for (const auto *a : d->specific_attrs<AnnotateAttr>()) {
      if (a->getAnnotation() == "crust.lifetime.source") {
        const auto *param = dyn_cast<ParmVarDecl>(d);
        const auto *fn = param ? dyn_cast<FunctionDecl>(param->getDeclContext()) : nullptr;
        if (!fn || !fn->getLexicalDeclContext()->isTranslationUnit()) return false;
        if (!returnPermission(fn)) return false;
      }
      if (!designatesVerification(a->getAnnotation()) &&
          !a->getAnnotation().starts_with("crust.trust.")) continue;
      if (!isa<FunctionDecl>(d) || !d->getLexicalDeclContext()->isTranslationUnit())
        return false;
    }
    return true;
  }
};

inline std::string annotation(const Decl *d) {
  if (!d->hasAttrs())
    return "";
  auto attrs = d->getAttrs();
  if (attrs.size() == 1)
    if (auto *a = dyn_cast<AnnotateAttr>(attrs.front()))
      return a->getAnnotation().str();
  return "<unsupported attributes>";
}
inline bool handle(QualType t) {
  return !t.hasQualifiers() && t->isPointerType() &&
         !t->getPointeeType().hasQualifiers() &&
         t->getPointeeType()->isStructureType() && !t->isVariablyModifiedType();
}
// C adjusts array and function formals to pointer types. Their written
// declarators may carry preconditions or evaluation that a pointer CFG omits.
inline bool plainParameter(const ParmVarDecl *parameter) {
  const auto original = parameter->getOriginalType();
  return !original->isArrayType() && !original->isFunctionType() &&
         !original->isVariablyModifiedType();
}
// A marker belongs to a ParmVarDecl. Its semantic position survives parameter
// renaming. Secondary pointers are borrowed just for this synchronous call.
struct BorrowedResult {
  unsigned source;
  bool explicitSource;
  bool shared;
  std::vector<unsigned> callBorrows;
};
inline std::optional<BorrowedResult> borrowedResult(const FunctionDecl *fn, ASTContext &ctx) {
  const auto mode = returnPermission(fn);
  if (!mode || !handle(fn->getReturnType()) || !fn->getNumParams() || fn->isVariadic() ||
      !fn->getType()->getAs<FunctionProtoType>()) return {};
  BorrowedResult result{0,false,mode->shared,{}};
  for (unsigned i = 0; i < fn->getNumParams(); ++i) {
    const auto *p = fn->getParamDecl(i);
    if (!plainParameter(p)) return {};
    const auto mode = annotation(p);
    if (mode == "crust.lifetime.source") {
      if (result.explicitSource) return {};
      result.source = i;
      result.explicitSource = true;
    } else if (mode == "crust.borrow") {
      if (!handle(p->getOriginalType())) return {};
      result.callBorrows.push_back(i);
      continue;
    } else if (mode.empty() && ctx.hasSameType(p->getOriginalType(), ctx.IntTy)) {
      continue;
    } else if (!mode.empty() || fn->getNumParams() != 1) {
      return {};
    }
    if (!handle(p->getOriginalType())) return {};
  }
  if (!result.explicitSource &&
      (fn->getNumParams() != 1 || fn->getParamDecl(0)->hasAttrs())) return {};
  const auto *source = fn->getParamDecl(result.source);
  if (!handle(source->getOriginalType()) ||
      !ctx.hasSameType(source->getOriginalType(),fn->getReturnType())) return {};
  return result;
}
inline std::string trustDescription(const FunctionDecl *fn, llvm::StringRef effect, ASTContext &ctx) {
  auto text = fn->getNameAsString() + "=" + effect.str() + " " +
              fn->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy());
  const auto result = borrowedResult(fn,ctx);
  if (result && result->explicitSource)
    text += " [result_from_arg=" + std::to_string(result->source) + "]";
  return text;
}
// Whole-object calls cannot inspect or replace a projected owner's pointer bits.
inline bool hasOwnedField(QualType t) {
  if (!handle(t)) return false;
  const auto *record = t->getPointeeType()->getAsRecordDecl()->getDefinition();
  if (!record) return false;
  for (const auto *field : record->fields())
    if (annotation(field) == "crust.own") return true;
  return false;
}
using crust::source::operand;
using crust::source::binding;
using crust::source::ReturnBody;
using crust::source::checkReturnedSource;
inline llvm::json::Object resultContract(const BorrowedResult &result) {
  llvm::json::Array others;
  for (auto i : result.callBorrows) others.push_back(static_cast<int64_t>(i));
  return llvm::json::Object{{"source_parameter",static_cast<int64_t>(result.source)},
      {"source_selection",result.explicitSource ? "explicit" : "elided"},
      {"permission",result.shared ? "shared" : "exclusive"},
      {"call_scoped_shared_parameters",std::move(others)}};
}
// Resolve exactly one immutable file-scope dispatch slot. Reading this table
// cannot evaluate user expressions or observe a replacement callback in C11.
inline const FunctionDecl *deepCallback(const Expr *callee, ASTContext &ctx,
                                 std::string &dispatch) {
  const auto *member = dyn_cast<MemberExpr>(operand(callee));
  if (!member || member->isArrow()) return nullptr;
  const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
  const auto *table = binding(member->getBase());
  if (!field || annotation(field) != "crust.callback.deep_destroy" ||
      !table || !table->isFileVarDecl() || table->getStorageClass() != SC_Static ||
      table->getTLSKind() != VarDecl::TLS_None ||
      table->hasAttrs() || !table->isFirstDecl() || table->getMostRecentDecl() != table ||
      !table->getType().isConstQualified() || table->getType().isVolatileQualified() ||
      !field->getParent()->isStruct() || field->getParent()->hasAttrs() ||
      std::distance(field->getParent()->field_begin(),field->getParent()->field_end()) != 1 ||
      !field->getType()->isFunctionPointerType() || field->getType().hasQualifiers())
    return nullptr;
  const auto *init = dyn_cast_or_null<InitListExpr>(table->getInit());
  if (!init || init->getNumInits() != 1) return nullptr;
  const auto *target = dyn_cast<DeclRefExpr>(operand(init->getInit(0)));
  const auto *fn = target ? dyn_cast<FunctionDecl>(target->getDecl()) : nullptr;
  if (!fn || annotation(fn) != "crust.trust.alloc.deep_destroy" ||
      !ctx.hasSameType(fn->getType(),field->getType()->getPointeeType())) return nullptr;
  dispatch = table->getNameAsString() + "." + field->getNameAsString() +
             "=crust.callback.deep_destroy " + fn->getNameAsString();
  return fn;
}
inline bool basePointer(QualType t) {
  if (t.hasQualifiers() || !t->isPointerType() || t->isVariablyModifiedType()) return false;
  auto object = t->getPointeeType();
  return !object.hasQualifiers() &&
         (object->isVoidType() || object->isIntegerType() ||
          (object->isStructureType() && object->isIncompleteType()));
}

// A leaf consume contract carries no child obligations. For newly admitted
// complete records, exclude pointer fields and unknown representations.
inline bool scalarRecordLayout(QualType object) {
  if (object.hasQualifiers()) return false;
  if (object->isIntegerType() || object->isRealFloatingType()) return true;
  const auto *decl = object->getAsRecordDecl();
  if (!decl || !(decl = decl->getDefinition()) || !decl->isStruct() || decl->hasAttrs() ||
      decl->field_empty()) return false;
  for (const auto *field : decl->fields())
    if (field->hasAttrs() || field->isBitField() || !field->getIdentifier() ||
        !scalarRecordLayout(field->getType())) return false;
  return true;
}
inline bool consumeBase(QualType t) {
  return basePointer(t) || (handle(t) && scalarRecordLayout(t->getPointeeType()));
}
inline std::string scalarSignatureType(ASTContext &ctx, QualType ty) {
  if (ctx.hasSameType(ty,ctx.IntTy)) return "int";
  if (ctx.hasSameType(ty,ctx.UnsignedIntTy)) return "uint";
  if (ctx.hasSameType(ty,ctx.LongTy)) return "long";
  if (ctx.hasSameType(ty,ctx.UnsignedLongTy)) return "ulong";
  if (ctx.hasSameType(ty,ctx.LongLongTy)) return "llong";
  if (ctx.hasSameType(ty,ctx.UnsignedLongLongTy)) return "ullong";
  return {};
}
struct ScalarInspection {
  const ParmVarDecl *source;
  const FieldDecl *field;
  int64_t onNull;
};

// An external allocator dispatch declaration bound by an explicit contract row.
// Formals are named by ordinal; the descriptor record is the pointee of the
// declared descriptor formal. Copy semantics belong to the declared interface.
struct AllocatorPrimitive {
  bool acquire = false;
  unsigned descriptor = 0, size = 0, base = 0;
  bool copyPreservesInstance = false;
  const RecordDecl *record = nullptr;
  // Declared alignment guarantee (bytes) of every successful acquisition: a
  // contract premise about the interface, not a property proved of its code.
  std::optional<unsigned> alignment = {};
  // M3 (`allocator_resize`): `size` is the requested extent, `oldSize` the old extent, `base` the
  // pointer to resize; failure preserves the allocation, success returns a fresh one of `size` bytes.
  bool resize = false;
  unsigned oldSize = 0;
  // M4 (R5): the interface declares the published content preservation of the first
  // min(old_size, new_size) bytes (`"preserves": "prefix"`).
  bool preservesPrefix = false;
};
// A consumed-record provider (entry contract E1-E7): the receiver formal is the
// first member of a live container record whose ownership the call receives.
struct ConsumedRecord {
  unsigned receiver;
  const RecordDecl *container;
  QualType containerType;
  const FieldDecl *firstMember, *descriptor, *owned, *extent;
  bool nullable;
  unsigned alignment;
  std::string name; // the contract's spelling of the container type
  // A borrowed receiver ("shared" or "exclusive"): the caller keeps ownership; none: consumed.
  std::optional<std::string> borrow = {};
  // Provider signature (M2a): further formals in signature order (ordinal, `size` or
  // `byte_source`), and an int result. The formals are declared only: they bind no slot,
  // value or region, and may only be discarded by a void cast.
  std::vector<std::pair<unsigned,std::string>> inputs = {};
  // M5: a byte source's trusted caller premises, each declared separately in the contract: a readable,
  // initialized region valid throughout the invocation of at least the value of a `size` formal (its
  // ordinal); non-overlap with the receiver's record and owned child; no interfering writes.
  struct SourcePremises { std::optional<unsigned> length; bool disjoint = false, unshared = false; };
  std::map<unsigned, SourcePremises> sources = {};
  bool scalar = false;
  // Symbolic scalar entry values (M2b): size_t members holding entry symbols, in contract order,
  // and declared relations between them (a <= b, or x > 0 => a <= b).
  std::vector<const FieldDecl *> scalars = {};
  struct Relation { const FieldDecl *a, *b, *ifPositive; };
  std::vector<Relation> relations = {};
  // M4: relations declared as exit obligations (over the members' current values at every return),
  // and the scalar member bounding the owned child's initialized prefix (entry premise E10 and exit
  // obligation).
  std::vector<Relation> exitRelations = {};
  const FieldDecl *initialized = nullptr;
  // L3b/L3c: the receiver's interface (an entry premise): the first member's function-pointer table, every slot
  // bound to a provider id of the dispatch targets embedded with the caller's graph.
  std::vector<std::pair<const FieldDecl *, unsigned>> interfaceSlots = {};
  // L3d: a receiver reached by a stable read-only access path from formal 0: each step's member and the
  // object type its value designates (explicitly, for a `void *` member); the last step's value is the
  // receiver &R->first, or null when the root is nullable.
  // E2: a step's member may be reached through embedded (non-pointer) struct members (`within`).
  // S1-B: a designated step may be read through a bound accessor (`accessor`), checked to be exactly the load.
  struct PathStep { const FieldDecl *member; QualType target; bool explicitDesignation; std::string designation = {};
                    std::vector<const FieldDecl *> within = {}; const FunctionDecl *accessor = nullptr; };
  std::vector<PathStep> path = {};
  // E2: a declared write of an integer member of the path object at `level` (< the path's length), its configured
  // byte range disjoint from that object's path member; values: formals used only as such a write's value.
  struct MemberAccess { unsigned level; std::vector<const FieldDecl *> within; const FieldDecl *member;
                        bool write = true; };  // S2: or a declared read (an unconstrained value, conditions only)
  std::vector<MemberAccess> accesses = {};
  // S2: imported read-only calls `int f(T *)` of the path object at `level`: a trusted contract, not verified; the
  // result unconstrained and used only in a condition.
  struct ImportedCall { const FunctionDecl *function; unsigned level; };
  std::vector<ImportedCall> imports = {};
  // M1: direct calls of qualified providers (pinned by the contract; bound and verified by the route): the callee's
  // canonical declaration, its target id, and the access-path level whose value is the call's first argument.
  struct DirectCallee { const FunctionDecl *function; unsigned id; unsigned level; bool nullable = false; };  // M1.2
  std::vector<DirectCallee> directCalls = {};
  std::set<unsigned> valueFormals = {};
  std::string predicate = "";
  bool rootNullable = false;
  std::string factory = {};  // the exporting factory named by the interface clause (imported provenance)
  // S1-C: an entry condition: the null state of a `void *` member of formal 0's object, read through its bound
  // accessor; it decides the source's test of that value, and only the selected branch is lowered.
  struct Condition { const FieldDecl *member; QualType target; std::string designation; const FunctionDecl *accessor;
                     bool null; };
  std::optional<Condition> condition = {};
  // DC1/DC2: a direct record: the receiver formal is the record itself (`T *`, or `const T *` for a shared loan),
  // with no embedded first member and no downcast.
  bool direct = false;
  bool constReceiver = false;
};
// A factory that exports one record from a declared allocator instance through its
// first member (the exported-record route). The exit premises mirror a consumed-
// record provider's entry premises. Other formals are discarded or one converted input.
struct ExportedRecord {
  unsigned allocator;
  std::set<unsigned> discarded;
  std::optional<unsigned> input;
  const RecordDecl *container;
  QualType containerType;
  const FieldDecl *firstMember, *descriptor, *owned, *extent;
  unsigned alignment;
  std::string name;
};
struct ParameterEffects {
  std::optional<AllocatorPrimitive> allocator;
  std::optional<ConsumedRecord> consumedRecord;
  std::optional<ExportedRecord> exportedRecord;
  // A pure query of a descriptor formal (an allocator-validity predicate).
  std::optional<unsigned> descriptorQuery;
  std::vector<unsigned> allocatorParameters; // Closed caller descriptor formals.
  std::vector<unsigned> consumes;
  std::vector<unsigned> shared;
  std::optional<ScalarInspection> inspection;
  bool closedScalar = false;
  const ParmVarDecl *exclusiveReceiver = nullptr;
  const FieldDecl *consumedMember = nullptr;
};
using BoundEffects = std::map<const FunctionDecl *, ParameterEffects>;
// E2: helpers for member accesses through access-path objects (configured layout, embedded members).
inline bool packedRecord(const RecordDecl *rec) {
  return rec->hasAttr<PackedAttr>() || rec->hasAttr<MaxFieldAlignmentAttr>();
}
// An embedded (non-pointer, non-array) struct member of a complete, unpacked struct (never a union).
inline const FieldDecl *embeddedField(const RecordDecl *rec, llvm::StringRef name) {
  rec = rec ? rec->getDefinition() : nullptr;
  if (!rec || rec->isUnion() || packedRecord(rec)) return nullptr;
  for (auto *f : rec->fields())
    if (f->getName() == name) {
      const auto *inner = f->getType()->getAsRecordDecl();
      if (f->isBitField() || f->getType().hasQualifiers() || !inner || inner->isUnion() || !inner->getDefinition() ||
          !f->getType()->isStructureType())
        return nullptr;
      return f;
    }
  return nullptr;
}
// A member's configured bit offset from its path object, through the embedded members leading to it.
inline uint64_t bitsAlong(ASTContext &ctx, const std::vector<const FieldDecl *> &within, const FieldDecl *member) {
  uint64_t at = 0;
  for (const auto *f : within) at += ctx.getFieldOffset(f);
  return at + ctx.getFieldOffset(member);
}
// The base object expression of `X->w1.w2…member` (an arrow into X, then dots through `within`).
inline const Expr *chainBase(const MemberExpr *m, const std::vector<const FieldDecl *> &within, const FieldDecl *member) {
  if (!m || m->getMemberDecl() != member) return nullptr;
  if (within.empty()) return m->isArrow() ? m->getBase() : nullptr;
  if (m->isArrow()) return nullptr;
  const Expr *base = m->getBase();
  for (size_t i = within.size(); i-- > 0;) {
    const auto *inner = dyn_cast<MemberExpr>(base->IgnoreParens());
    if (!inner || inner->getMemberDecl() != within[i] || inner->isArrow() != (i == 0)) return nullptr;
    base = inner->getBase();
  }
  return base;
}
inline std::string dottedMember(const std::vector<const FieldDecl *> &within, const FieldDecl *member) {
  std::string out;
  for (const auto *f : within) out += f->getNameAsString() + ".";
  return out + member->getNameAsString();
}

inline bool bindContracts(ASTContext &ctx, const char *path, BoundEffects &effects,
                   const std::string &selected = {}) {
  auto refuseDecl = [&](const NamedDecl *decl, llvm::StringRef reason) {
    if (!selected.empty()) {
      auto &diagnostics = ctx.getDiagnostics();
      diagnostics.Report(decl->getLocation(), diagnostics.getCustomDiagID(
          DiagnosticsEngine::Error, "CR851: %0 on %1"))
          << reason << decl->getQualifiedNameAsString();
    }
    return false;
  };
  std::ifstream input(path);
  std::string bytes(65537, '\0');
  input.read(bytes.data(), bytes.size());
  if (!input.eof() || input.bad() || input.gcount() == 0 || input.gcount() > 65536) return false;
  bytes.resize(input.gcount());
  auto parsed = llvm::json::parse(bytes);
  if (!parsed) { llvm::consumeError(parsed.takeError()); return false; }
  const auto *rows = parsed->getAsArray();
  if (!rows || rows->empty()) return false;
  for (const auto &row : *rows) {
    const auto *o = row.getAsObject();
    if (!o || o->size() != 5) return false;
    const auto name = o->getString("function"), linkage = o->getString("linkage"),
               effect = o->getString("effect"), evidence = o->getString("evidence");
    if (!name || !linkage || !effect || !evidence) return false;
    const bool checked = *evidence == "definition";
    if ((!checked && *evidence != "assumed") ||
        (checked && !selected.empty() && *name != selected && *effect != "scalar_function" && *effect != "descriptor_query"))
      return false;
    FunctionDecl *fn = nullptr;
    for (auto *d : ctx.getTranslationUnitDecl()->decls())
      if (auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == *name && !f->isImplicit()) {
        if (fn && (selected.empty() || fn->getCanonicalDecl() != f->getCanonicalDecl())) return false;
        if (!fn || f->doesThisDeclarationHaveABody()) fn = f;
      }
    if (!fn) return false;
    if (checked != fn->doesThisDeclarationHaveABody())
      return refuseDecl(fn, "evidence designation disagrees with definition availability");
    if (*linkage != (fn->getFormalLinkage() == Linkage::Internal ? "internal" : "external"))
      return refuseDecl(fn, "contract linkage mismatch");
    for (auto *decl : fn->redecls()) {
      if (decl->isVariadic() || !decl->getType()->getAs<FunctionProtoType>() ||
          !ctx.hasSameType(decl->getType(),fn->getType())) return false;
      for (auto *attr : decl->getAttrs())
        if (!isa<BuiltinAttr>(attr) || checked || !decl->getBuiltinID() ||
            (!ctx.BuiltinInfo.isPredefinedLibFunction(decl->getBuiltinID()) || ctx.BuiltinInfo.isUnevaluated(decl->getBuiltinID())))
          return refuseDecl(decl, std::string("unsupported attribute ") + attr->getSpelling());
      for (auto *param : decl->parameters())
        if (!plainParameter(param) || param->hasAttrs()) return false;
    }
    ParameterEffects parameters;
    if (*effect == "allocator_resize") {
      // M3: {descriptor, base, old_size, new_size}: `void *f(D *d, void *p, size_t old, size_t new)`.
      const auto *clause = o->getObject("parameter");
      const auto preserves = clause ? clause->getString("preserves") : std::nullopt;
      if (checked || selected.empty() || !clause || clause->size() != (preserves ? 5u : 4u) ||
          (preserves && *preserves != "prefix") || fn->getNumParams() != 4 ||
          fn->getFormalLinkage() != Linkage::External)
        return refuseDecl(fn, "malformed allocator interface contract");
      const auto descriptor = clause->getInteger("descriptor"), base = clause->getInteger("base");
      const auto oldSize = clause->getInteger("old_size"), newSize = clause->getInteger("new_size");
      if (!descriptor || !base || !oldSize || !newSize) return refuseDecl(fn, "malformed allocator interface contract");
      const std::set<int64_t> ordinals{*descriptor, *base, *oldSize, *newSize};
      if (ordinals.size() != 4 || *ordinals.begin() < 0 || *ordinals.rbegin() >= 4)
        return refuseDecl(fn, "allocator contract formals must be distinct declared positions");
      const auto descriptorType = fn->getParamDecl(*descriptor)->getOriginalType();
      const auto *record = handle(descriptorType) ? descriptorType->getPointeeType()->getAsRecordDecl() : nullptr;
      if (!record || !(record = record->getDefinition()) || !record->isStruct() || record->hasAttrs() ||
          !ctx.hasSameType(fn->getParamDecl(*oldSize)->getOriginalType(), ctx.getSizeType()) ||
          !ctx.hasSameType(fn->getParamDecl(*newSize)->getOriginalType(), ctx.getSizeType()) ||
          !ctx.hasSameType(fn->getParamDecl(*base)->getOriginalType(), ctx.VoidPtrTy) ||
          !ctx.hasSameType(fn->getReturnType(), ctx.VoidPtrTy))
        return refuseDecl(fn, "allocator interface declaration differs from contract");
      AllocatorPrimitive prim{false, static_cast<unsigned>(*descriptor), static_cast<unsigned>(*newSize),
                              static_cast<unsigned>(*base), false, record, std::nullopt};
      prim.resize = true;
      prim.oldSize = static_cast<unsigned>(*oldSize);
      prim.preservesPrefix = preserves.has_value();
      parameters.allocator = prim;
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "allocator_acquire" || *effect == "allocator_release") {
      const bool acquire = *effect == "allocator_acquire";
      const auto *clause = o->getObject("parameter");
      const unsigned arity = acquire ? 2 : 3;
      const auto alignment = acquire && clause ? clause->getInteger("alignment") : std::nullopt;
      if (checked || selected.empty() || !clause || clause->size() != (alignment ? 4u : 3u) ||
          fn->getNumParams() != arity || fn->getFormalLinkage() != Linkage::External ||
          (alignment && (*alignment <= 0 || *alignment > 65536 || (*alignment & (*alignment - 1)))))
        return refuseDecl(fn, "malformed allocator interface contract");
      const auto descriptor = clause->getInteger("descriptor"), size = clause->getInteger("size");
      const auto base = clause->getInteger("base");
      const auto copy = clause->getString("copy");
      if (!descriptor || !size || (acquire ? (!copy || (*copy != "same_instance" && *copy != "none")) : !base))
        return refuseDecl(fn, "malformed allocator interface contract");
      std::set<int64_t> ordinals{*descriptor, *size};
      if (!acquire) ordinals.insert(*base);
      if (ordinals.size() != arity || *ordinals.begin() < 0 || *ordinals.rbegin() >= static_cast<int64_t>(arity))
        return refuseDecl(fn, "allocator contract formals must be distinct declared positions");
      const auto descriptorType = fn->getParamDecl(*descriptor)->getOriginalType();
      const auto *record = handle(descriptorType) ? descriptorType->getPointeeType()->getAsRecordDecl() : nullptr;
      if (!record || !(record = record->getDefinition()) || !record->isStruct() || record->hasAttrs() ||
          !ctx.hasSameType(fn->getParamDecl(*size)->getOriginalType(), ctx.getSizeType()) ||
          !ctx.hasSameType(fn->getReturnType(), acquire ? ctx.VoidPtrTy : ctx.VoidTy) ||
          (!acquire && !ctx.hasSameType(fn->getParamDecl(*base)->getOriginalType(), ctx.VoidPtrTy)))
        return refuseDecl(fn, "allocator interface declaration differs from contract");
      for (auto *field : record->fields())
        if (field->isBitField() || field->getType().isVolatileQualified())
          return refuseDecl(fn, "unsupported allocator descriptor member");
      parameters.allocator = AllocatorPrimitive{acquire, static_cast<unsigned>(*descriptor), static_cast<unsigned>(*size),
          acquire ? 0u : static_cast<unsigned>(*base), acquire && *copy == "same_instance", record,
          alignment ? std::optional<unsigned>(static_cast<unsigned>(*alignment)) : std::nullopt};
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "descriptor_query") {
      // {descriptor}: an int predicate over one descriptor formal. Its purity is
      // checked against the inline definition by source correspondence.
      const auto *clause = o->getObject("parameter");
      const auto descriptor = clause ? clause->getInteger("descriptor") : std::nullopt;
      if (!checked || !clause || clause->size() != 1 || !descriptor || *descriptor != 0 || fn->getNumParams() != 1 ||
          !ctx.hasSameType(fn->getReturnType(), ctx.IntTy) || !fn->getParamDecl(0)->getType()->isPointerType())
        return refuseDecl(fn, "malformed descriptor query contract");
      parameters.descriptorQuery = 0;
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "exported_record") {
      // {allocator, discarded, input, container, first_member, alignment, descriptor, owned, extent}
      const auto *clause = o->getObject("parameter");
      const auto allocator = clause ? clause->getInteger("allocator") : std::nullopt;
      const auto alignment = clause ? clause->getInteger("alignment") : std::nullopt;
      const auto input = clause ? clause->getInteger("input") : std::nullopt;
      const auto *discarded = clause ? clause->getArray("discarded") : nullptr;
      const auto container = clause ? clause->getString("container") : std::nullopt;
      const auto first = clause ? clause->getString("first_member") : std::nullopt;
      const auto descriptor = clause ? clause->getString("descriptor") : std::nullopt;
      const auto owned = clause ? clause->getString("owned") : std::nullopt;
      const auto extent = clause ? clause->getString("extent") : std::nullopt;
      if (!checked || selected.empty() || *name != selected || !clause || clause->size() != 9 || !allocator ||
          !alignment || *alignment <= 0 || *alignment > 4096 || (*alignment & (*alignment - 1)) || !input || !discarded ||
          !container || !first || !descriptor || !owned || !extent || !fn->getReturnType()->isPointerType())
        return refuseDecl(fn, "malformed exported-record contract");
      ExportedRecord e{static_cast<unsigned>(*allocator),{},std::nullopt,nullptr,QualType(),nullptr,nullptr,nullptr,nullptr,
                       static_cast<unsigned>(*alignment),container->str()};
      std::set<int64_t> ordinals{*allocator};
      if (*input >= 0) { e.input = static_cast<unsigned>(*input); ordinals.insert(*input); }
      for (const auto &d : *discarded) {
        const auto ordinal = d.getAsInteger();
        if (!ordinal || !ordinals.insert(*ordinal).second) return refuseDecl(fn, "exported-record formals overlap");
        e.discarded.insert(static_cast<unsigned>(*ordinal));
      }
      if (ordinals.size() != fn->getNumParams() || *ordinals.begin() < 0 ||
          *ordinals.rbegin() >= static_cast<int64_t>(fn->getNumParams()))
        return refuseDecl(fn, "exported-record formals differ from the declaration");
      const RecordDecl *record = nullptr;
      for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
        const RecordDecl *candidate = nullptr;
        QualType type;
        if (auto *td = dyn_cast<TypedefNameDecl>(d); td && td->getName() == *container) {
          type = td->getUnderlyingType();
          candidate = type->getAsRecordDecl();
        } else if (auto *rd = dyn_cast<RecordDecl>(d); rd && rd->getName() == *container && rd->isCompleteDefinition()) {
          candidate = rd;
          type = ctx.getCanonicalTagType(rd);
        }
        if (!candidate || !(candidate = candidate->getDefinition())) continue;
        if (record && record != candidate) return refuseDecl(fn, "ambiguous exported container");
        record = candidate;
        e.containerType = type;
      }
      if (!record || !record->isStruct() || record->hasAttrs() || record->field_empty())
        return refuseDecl(fn, "unresolved exported container");
      e.container = record;
      for (auto *field : record->fields()) {
        if (field->getName() == *first) e.firstMember = field;
        if (field->getName() == *descriptor) e.descriptor = field;
        if (field->getName() == *owned) e.owned = field;
        if (field->getName() == *extent) e.extent = field;
      }
      const auto *result = fn->getReturnType()->getPointeeType()->getAsRecordDecl();
      if (!e.firstMember || *record->field_begin() != e.firstMember || ctx.getFieldOffset(e.firstMember) != 0 ||
          e.firstMember->getType().hasQualifiers() || !result || !e.firstMember->getType()->getAsRecordDecl() ||
          e.firstMember->getType()->getAsRecordDecl()->getDefinition() != result->getDefinition() ||
          fn->getReturnType()->getPointeeType().hasQualifiers())
        return refuseDecl(fn, "exported result is not the container's first member");
      if (!e.descriptor || !e.owned || !e.extent || e.owned == e.descriptor ||
          e.extent->getType().hasQualifiers() || !ctx.hasSameType(e.extent->getType(), ctx.getSizeType()) ||
          !e.owned->getType()->isObjectPointerType() || e.owned->getType().hasQualifiers() ||
          !e.descriptor->getType()->isPointerType() || e.descriptor->getType().hasQualifiers())
        return refuseDecl(fn, "exported-record members differ from contract");
      if (*alignment % ctx.getTypeAlignInChars(e.containerType).getQuantity())
        return refuseDecl(fn, "exit alignment below the container's alignment");
      if (e.input && !fn->getParamDecl(*e.input)->getType()->isPointerType())
        return refuseDecl(fn, "converted input is not a pointer formal");
      parameters.exportedRecord = e;
      parameters.closedScalar = true;
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "consumed_record" || *effect == "borrowed_record") {
      // {receiver, container, first_member, alignment, descriptor, owned, nullable, extent}, and for a
      // borrowed receiver its mode: the caller keeps ownership of the record.
      const bool borrowing = *effect == "borrowed_record";
      const auto *clause = o->getObject("parameter");
      const auto mode = borrowing && clause ? clause->getString("mode") : std::nullopt;
      if (borrowing && (!mode || (*mode != "shared" && *mode != "exclusive")))
        return refuseDecl(fn, "malformed borrowed-receiver contract");
      const auto receiver = clause ? clause->getInteger("receiver") : std::nullopt;
      const auto alignment = clause ? clause->getInteger("alignment") : std::nullopt;
      const auto nullable = clause ? clause->getBoolean("nullable") : std::nullopt;
      const auto container = clause ? clause->getString("container") : std::nullopt;
      const auto first = clause ? clause->getString("first_member") : std::nullopt;
      // DC1/DC2: a direct record (function_effects.normalize): borrowed only, no first member.
      const bool directRecord = clause && clause->getString("designation") == llvm::StringRef("direct");
      if (clause && clause->get("designation") && (!directRecord || !borrowing || first))
        return refuseDecl(fn, "unsupported direct-record contract");
      const auto descriptor = clause ? clause->getString("descriptor") : std::nullopt;
      const auto owned = clause ? clause->getString("owned") : std::nullopt;
      const auto extent = clause ? clause->getString("extent") : std::nullopt;
      // Provider signature (M2a): further formals and an int result.
      std::vector<std::pair<unsigned,std::string>> inputs;
      std::map<unsigned, ConsumedRecord::SourcePremises> sources;
      // E2: the record of each path level, the declared member writes and the value formals.
      std::vector<const RecordDecl *> levelRecords;
      std::vector<ConsumedRecord::MemberAccess> memberAccesses;
      std::vector<ConsumedRecord::ImportedCall> importedCalls;
      std::vector<ConsumedRecord::DirectCallee> directCallees;
      std::set<unsigned> valueFormalSet;
      bool signatureOk = true;
      if (const auto *list = clause ? clause->getArray("inputs") : nullptr) {
        signatureOk = !list->empty();
        for (size_t k = 0; signatureOk && k < list->size(); ++k) {
          const auto *x = (*list)[k].getAsObject();
          const auto ordinal = x ? x->getInteger("parameter") : std::nullopt;
          const auto kind = x ? x->getString("kind") : std::nullopt;
          size_t keys = 2;
          ConsumedRecord::SourcePremises premises;
          if (x) {
            // M5: optional byte-source premises (normalized by function_effects / native_route).
            if (const auto *r = x->getObject("region")) {
              const auto len = r->getInteger("length");
              signatureOk = len && *len > 0 && r->size() == 1;
              if (len) premises.length = static_cast<unsigned>(*len);
              ++keys;
            } else if (x->get("region")) signatureOk = false;
            for (const char *flag : {"disjoint", "unshared"})
              if (x->get(flag)) {
                signatureOk = signatureOk && x->getBoolean(flag) == std::optional<bool>(true);
                (std::string(flag) == "disjoint" ? premises.disjoint : premises.unshared) = true;
                ++keys;
              }
          }
          signatureOk = signatureOk && x && x->size() == keys && ordinal && *ordinal == static_cast<int64_t>(k + 1) &&
                        kind && (*kind == "size" || *kind == "byte_source") && (keys == 2 || *kind == "byte_source");
          if (signatureOk) {
            inputs.emplace_back(static_cast<unsigned>(*ordinal), kind->str());
            if (keys > 2) sources[static_cast<unsigned>(*ordinal)] = premises;
          }
        }
        for (const auto &source : sources) {
          const auto length = source.second.length;
          signatureOk = signatureOk && (!length || std::any_of(inputs.begin(), inputs.end(), [&](const auto &in) {
            return in.first == *length && in.second == "size"; }));
        }
      } else if (clause && clause->get("inputs")) signatureOk = false;
      const auto resultKind = clause ? clause->getString("result") : std::nullopt;
      const bool scalarResult = resultKind && *resultKind == "scalar";
      if (clause && clause->get("result") && !scalarResult) signatureOk = false;
      const auto *scalarNames = clause ? clause->getArray("scalars") : nullptr;
      const auto *relationList = clause ? clause->getArray("relations") : nullptr;
      const auto *exitList = clause ? clause->getArray("exit_relations") : nullptr;
      const auto initializedName = clause ? clause->getString("initialized") : std::nullopt;
      const auto *interfaceClause = clause ? clause->getObject("interface") : nullptr;
      if (clause && clause->get("interface") && !interfaceClause) signatureOk = false;
      const auto *pathClause = clause ? clause->getObject("path") : nullptr;
      if (clause && clause->get("path") && (!pathClause || !interfaceClause)) signatureOk = false;
      if (clause && ((clause->get("scalars") && !scalarNames) || (clause->get("relations") && !relationList) ||
                     (clause->get("exit_relations") && !exitList) || (clause->get("initialized") && !initializedName)))
        signatureOk = false;
      const size_t clauseKeys = (clause && clause->get("predicate") ? 1u : 0u) + (borrowing ? 9u : 8u) + (inputs.empty() ? 0u : 1u) + (scalarResult ? 1u : 0u) +
                                (scalarNames ? 1u : 0u) + (relationList ? 1u : 0u) + (exitList ? 1u : 0u) +
                                (initializedName ? 1u : 0u) + (interfaceClause ? 1u : 0u) + (pathClause ? 1u : 0u) +
                                (clause && clause->get("accesses") ? 1u : 0u) + (clause && clause->get("values") ? 1u : 0u) +
                                (clause && clause->get("imports") ? 1u : 0u) + (clause && clause->get("calls") ? 1u : 0u) +
                                (clause && clause->get("condition") ? 1u : 0u);  // S1-C
      if (!checked || selected.empty() || *name != selected || !clause || !signatureOk || clause->size() != clauseKeys ||
          !receiver || *receiver != 0 || !alignment || *alignment <= 0 || *alignment > 4096 ||
          (*alignment & (*alignment - 1)) || !nullable || !container || (!first && !directRecord) || !descriptor ||
          !owned || !extent)
        return refuseDecl(fn, "malformed consumed-record contract");
      // DC1/DC2: only the formally covered subset (DirectRecord.lean): no interface, path, accesses, values,
      // imports, calls or entry condition.
      if (directRecord)
        for (const char *k : {"interface", "path", "accesses", "values", "imports", "calls", "condition"})
          if (clause->get(k)) return refuseDecl(fn, "unsupported direct-record clause");
      // The declaration's signature: the receiver, then exactly the declared formals in order,
      // and a void or int result as declared.
      std::set<unsigned> values;
      if (const auto *list = clause ? clause->getArray("values") : nullptr)
        for (const auto &v : *list) {
          const auto n = v.getAsInteger();
          if (!n || *n <= static_cast<int64_t>(inputs.size()) || !values.insert(static_cast<unsigned>(*n)).second)
            return refuseDecl(fn, "malformed consumed-record contract");
        }
      for (unsigned k : values)
        if (k >= fn->getNumParams() || !ctx.hasSameType(fn->getParamDecl(k)->getType(), ctx.IntTy))
          return refuseDecl(fn, "provider formal type differs from its contract");
      valueFormalSet = values;
      if (fn->getNumParams() != 1 + inputs.size() + values.size() ||
          !(scalarResult ? ctx.hasSameType(fn->getReturnType(), ctx.IntTy) : fn->getReturnType()->isVoidType()))
        return refuseDecl(fn, "provider signature differs from its contract");
      const auto *formal = fn->getParamDecl(0);
      const RecordDecl *base = handle(formal->getOriginalType()) ? formal->getType()->getPointeeType()->getAsRecordDecl() : nullptr;
      // DC2: a direct receiver may be `const T *` only for a shared loan; `const` grants nothing and premises nothing.
      const auto receiverQuals = formal->getType()->isPointerType() ? formal->getType()->getPointeeType().getQualifiers()
                                                                     : Qualifiers();
      const bool constReceiver = directRecord && receiverQuals == Qualifiers::fromCVRMask(Qualifiers::Const);
      if (constReceiver && !formal->getOriginalType().hasQualifiers() && !formal->getType()->isVariablyModifiedType() &&
          formal->getType()->getPointeeType()->isStructureType())
        base = formal->getType()->getPointeeType()->getAsRecordDecl();
      if (constReceiver && *mode != "shared")
        return refuseDecl(formal, "a const direct receiver admits only a shared loan");
      if (!base || (receiverQuals.hasQualifiers() && !constReceiver) || formal->getType().hasQualifiers())
        return refuseDecl(formal, "consumed receiver is not an unqualified record pointer");
      // L3d: the access path from formal 0 to the receiver. Each step reads a pointer member (never volatile)
      // of the object the previous step designates; a `void *` member's object type is designated explicitly
      // by the contract (never inferred); the last step's value designates the container's first member.
      std::vector<ConsumedRecord::PathStep> pathSteps;
      bool rootNullable = false;
      std::optional<ConsumedRecord::Condition> entryCondition;  // S1-C
      if (pathClause) {
        auto namedRecord = [&](llvm::StringRef name) -> QualType {
          QualType found;
          for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
            if (auto *td = dyn_cast<TypedefNameDecl>(d); td && td->getName() == name && td->getUnderlyingType()->getAsRecordDecl())
              found = found.isNull() ? td->getUnderlyingType() : QualType();
            else if (auto *rd = dyn_cast<RecordDecl>(d); rd && rd->getName() == name && rd->isCompleteDefinition())
              found = found.isNull() ? ctx.getCanonicalTagType(rd) : found;
          }
          return found;
        };
        const auto *list = pathClause->getArray("steps");
        const auto nul = pathClause->getBoolean("nullable");
        if (!list || list->empty() || !nul) return refuseDecl(fn, "malformed access path");
        rootNullable = *nul;
        // S1-B: the one definition of `name` in this unit, if its body is exactly `return (T *)p->member;`, p its
        // only parameter (a pointer to `rec`, possibly const), T `target`; otherwise null.
        auto bindAccessor = [&](llvm::StringRef name, const FieldDecl *field, const RecordDecl *rec,
                                QualType target) -> const FunctionDecl * {
          const FunctionDecl *accessor = nullptr;
          for (auto *d : ctx.getTranslationUnitDecl()->decls())
            if (auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == name && f->doesThisDeclarationHaveABody())
              accessor = accessor ? nullptr : f;
          const auto *body = accessor ? dyn_cast<CompoundStmt>(accessor->getBody()) : nullptr;
          const auto *ret = body && body->size() == 1 ? dyn_cast<ReturnStmt>(body->body_front()) : nullptr;
          const auto *cast = ret && ret->getRetValue() ? dyn_cast<CStyleCastExpr>(ret->getRetValue()->IgnoreParens()) : nullptr;
          const auto *load = cast && cast->getCastKind() == CK_BitCast ? dyn_cast<ImplicitCastExpr>(cast->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *mem = load && load->getCastKind() == CK_LValueToRValue ? dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *base = mem && mem->isArrow() && mem->getMemberDecl() == field ? dyn_cast<ImplicitCastExpr>(mem->getBase()->IgnoreParens()) : nullptr;
          const auto *ref = base && base->getCastKind() == CK_LValueToRValue ? dyn_cast<DeclRefExpr>(base->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *parm = accessor && accessor->getNumParams() == 1 ? accessor->getParamDecl(0) : nullptr;
          const auto ptype = parm ? parm->getType() : QualType();
          if (!ref || !parm || ref->getDecl() != parm || !ptype->isPointerType() || !rec ||
              !ptype->getPointeeType()->getAsRecordDecl() ||
              ptype->getPointeeType()->getAsRecordDecl()->getDefinition() != rec ||
              !ctx.hasSameType(cast->getType(), ctx.getPointerType(target)) ||
              !ctx.hasSameType(accessor->getReturnType(), ctx.getPointerType(target)) || accessor->hasAttrs())
            return nullptr;
          return accessor;
        };
        const RecordDecl *current = base;
        levelRecords.clear();
        levelRecords.push_back(base ? base->getDefinition() : nullptr);
        for (size_t k = 0; k < list->size(); ++k) {
          const auto *x = (*list)[k].getAsObject();
          const auto member = x ? x->getString("member") : std::nullopt;
          const auto designates = x ? x->getString("designates") : std::nullopt;
          // E2: the embedded struct members leading to the step's pointer member
          std::vector<const FieldDecl *> within;
          if (const auto *w = x ? x->getArray("within") : nullptr)
            for (const auto &name : *w) {
              const auto n = name.getAsString();
              const FieldDecl *inner = n ? embeddedField(current, *n) : nullptr;
              if (!inner) return refuseDecl(fn, "access path member differs from its declaration");
              within.push_back(inner);
              current = inner->getType()->getAsRecordDecl()->getDefinition();
            }
          const FieldDecl *field = nullptr;
          if (current && (current = current->getDefinition()) && member)
            for (auto *f : current->fields()) if (f->getName() == *member) field = f;
          if (current && (current->isUnion() || packedRecord(current)))
            return refuseDecl(fn, "access path member differs from its declaration");
          if (!field || field->isBitField() || field->getType().hasQualifiers() || !field->getType()->isPointerType() ||
              field->getType()->getPointeeType().isVolatileQualified())
            return refuseDecl(fn, "access path member differs from its declaration");
          QualType target;
          const QualType pointee = field->getType()->getPointeeType();
          if (designates) {
            if (!pointee->isVoidType() || pointee.hasQualifiers())
              return refuseDecl(fn, "an explicit designation applies to a void * member only");
            target = namedRecord(*designates);
          } else {
            if (pointee->isVoidType()) return refuseDecl(fn, "a void * path member needs an explicit designation");
            target = pointee;
          }
          if (target.isNull() || target.hasQualifiers() || !target->getAsRecordDecl() ||
              !target->getAsRecordDecl()->getDefinition())
            return refuseDecl(fn, "access path step does not designate a complete record");
          // S1-B: a bound accessor of this step: a definition of this unit whose body is exactly
          // `return (T *)p->member;`, p its only parameter (a pointer to this level's record, possibly const), T the
          // designation. Bound from the source; never assumed.
          const FunctionDecl *accessor = nullptr;
          if (const auto name = x ? x->getString("accessor") : std::nullopt) {
            if (!designates || !within.empty()) return refuseDecl(fn, "a bound accessor reads a designated step only");
            accessor = bindAccessor(*name, field, levelRecords.back(), target);
            if (!accessor)
              return refuseDecl(fn, "the bound accessor is not exactly the load of the step's member cast to its designation");
          }
          pathSteps.push_back({field, target, designates.has_value(), designates ? designates->str() : std::string(), within,
                               accessor});
          current = target->getAsRecordDecl();
          levelRecords.push_back(current ? current->getDefinition() : nullptr);
        }
        // S1-C: the entry condition: a `void *` member of formal 0's record (never embedded), designating a complete
        // record, read through its bound accessor. A non-null condition is the path's first step (P1 premises it);
        // a null one never is (P1 would contradict it).
        if (const auto *c = clause->getObject("condition")) {
          const auto m = c->getString("member"), d = c->getString("designates"), a = c->getString("accessor");
          const auto nul = c->getBoolean("null");
          const RecordDecl *root = levelRecords.front();
          const FieldDecl *field = nullptr;
          if (root && m && !root->isUnion() && !packedRecord(root))
            for (auto *f : root->fields()) if (f->getName() == *m) field = f;
          if (!d || !a || !nul || !field || field->isBitField() || field->getType().hasQualifiers() ||
              !field->getType()->isPointerType() || !field->getType()->getPointeeType()->isVoidType() ||
              field->getType()->getPointeeType().hasQualifiers())
            return refuseDecl(fn, "the condition member differs from its declaration");
          const QualType target = namedRecord(*d);
          if (target.isNull() || target.hasQualifiers() || !target->getAsRecordDecl() ||
              !target->getAsRecordDecl()->getDefinition())
            return refuseDecl(fn, "the condition does not designate a complete record");
          const FunctionDecl *accessor = bindAccessor(*a, field, root, target);
          if (!accessor)
            return refuseDecl(fn, "the condition accessor is not exactly the load of its member cast to its designation");
          const auto &first = pathSteps.front();
          if (*nul ? first.member == field
                   : (first.member != field || !first.explicitDesignation || first.designation != *d ||
                      first.accessor != accessor || !first.within.empty()))
            return refuseDecl(fn, *nul ? "a null condition contradicts the path's first-step premise"
                                       : "a non-null condition is not the path's first step");
          entryCondition = ConsumedRecord::Condition{field, target, d->str(), accessor, *nul};
        }
        base = current;
        // E2: the declared member writes on the path objects, each disjoint from its object's path member.
        if (const auto *list = clause->getArray("accesses")) {
          for (const auto &item : *list) {
            const auto *x = item.getAsObject();
            const auto level = x ? x->getInteger("level") : std::nullopt;
            const auto member = x ? x->getString("member") : std::nullopt;
            const bool write = x && x->getString("access") == llvm::StringRef("write");
            if (!x || !level || *level < 0 || static_cast<size_t>(*level) >= pathSteps.size() || !member ||
                (!write && x->getString("access") != llvm::StringRef("read")))
              return refuseDecl(fn, "malformed member access");
            const RecordDecl *rec = levelRecords[*level];
            std::vector<const FieldDecl *> within;
            if (const auto *w = x->getArray("within"))
              for (const auto &name : *w) {
                const auto n = name.getAsString();
                const FieldDecl *inner = n ? embeddedField(rec, *n) : nullptr;
                if (!inner) return refuseDecl(fn, "member access differs from its declaration");
                within.push_back(inner);
                rec = inner->getType()->getAsRecordDecl()->getDefinition();
              }
            const FieldDecl *field = nullptr;
            if (rec && !rec->isUnion() && !packedRecord(rec))
              for (auto *f : rec->fields()) if (f->getName() == *member) field = f;
            if (!field || field->isBitField() || field->getType().hasQualifiers() || !field->getType()->isIntegerType())
              return refuseDecl(fn, "member access differs from its declaration");
            if (!write) {  // S2: a read changes no storage: no disjointness to check
              memberAccesses.push_back({static_cast<unsigned>(*level), within, field, false});
              continue;
            }
            const auto &step = pathSteps[*level];
            const uint64_t at = bitsAlong(ctx, within, field), width = ctx.getTypeSize(field->getType());
            const uint64_t pathAt = bitsAlong(ctx, step.within, step.member), pathWidth = ctx.getTypeSize(step.member->getType());
            if (!(at + width <= pathAt || pathAt + pathWidth <= at))
              return refuseDecl(fn, "a member write overlaps the access path's storage");
            memberAccesses.push_back({static_cast<unsigned>(*level), within, field, true});
          }
        }
        // S2: imported read-only calls of a path object, each an `int` function of one pointer to that object's
        // record type, declared (not necessarily defined) in this unit.
        if (const auto *list = clause->getArray("imports")) {
          for (const auto &item : *list) {
            const auto *x = item.getAsObject();
            const auto name = x ? x->getString("function") : std::nullopt;
            const auto level = x ? x->getInteger("argument") : std::nullopt;
            if (!x || !name || !level || *level < 0 || static_cast<size_t>(*level) >= pathSteps.size())
              return refuseDecl(fn, "malformed imported call");
            const FunctionDecl *callee = nullptr;
            for (auto *d : ctx.getTranslationUnitDecl()->decls())
              if (auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == *name) callee = f->getCanonicalDecl();
            const RecordDecl *rec = levelRecords[*level];
            const bool typed = callee && callee->getNumParams() == 1 && !callee->isVariadic() &&
                               ctx.hasSameType(callee->getReturnType(), ctx.IntTy) && rec &&
                               callee->getParamDecl(0)->getType()->isPointerType() &&
                               callee->getParamDecl(0)->getType()->getPointeeType()->getAsRecordDecl() &&
                               callee->getParamDecl(0)->getType()->getPointeeType()->getAsRecordDecl()->getDefinition() ==
                                   rec->getDefinition() &&
                               !callee->getParamDecl(0)->getType()->getPointeeType().isVolatileQualified();
            if (!typed) return refuseDecl(fn, "imported call differs from its declaration");
            importedCalls.push_back({callee, static_cast<unsigned>(*level)});
          }
        }
        // M1: direct callees, by their canonical declaration in this unit (never resolved by name alone across units).
        if (const auto *list = clause->getArray("calls")) {
          for (const auto &item : *list) {
            const auto *x = item.getAsObject();
            const auto name = x ? x->getString("function") : std::nullopt;
            const auto id = x ? x->getInteger("id") : std::nullopt;
            const auto level = x ? x->getInteger("argument") : std::nullopt;
            if (!x || !name || !id || *id < 0 || !level || *level < 0 || static_cast<size_t>(*level) > pathSteps.size())
              return refuseDecl(fn, "malformed direct call");
            const FunctionDecl *callee = nullptr;
            for (auto *d : ctx.getTranslationUnitDecl()->decls())
              if (auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == *name) callee = f->getCanonicalDecl();
            if (!callee || callee == fn->getCanonicalDecl() || callee->getNumParams() < 1 || callee->isVariadic())
              return refuseDecl(fn, "direct callee differs from its declaration");
            // M1.2: a pinned nullable-entry callee (`nullable`: true) is called by `call_nullable`
            directCallees.push_back({callee, static_cast<unsigned>(*id), static_cast<unsigned>(*level),
                                     x->getBoolean("nullable").value_or(false)});
          }
        }
      }
      for (const auto &[ordinal, kind] : inputs) {
        const auto *param = fn->getParamDecl(ordinal);
        const QualType type = param->getType();
        bool ok = !param->hasAttrs() && !type.hasQualifiers();
        if (kind == "size") ok = ok && ctx.hasSameType(type, ctx.getSizeType());
        else {
          // A byte source: a pointer to const (signed, unsigned or plain) char or const void.
          const auto pointee = type->isPointerType() ? type->getPointeeType() : QualType();
          ok = ok && !pointee.isNull() && pointee.isConstQualified() && !pointee.isVolatileQualified() &&
               !pointee.isRestrictQualified() &&
               (pointee->isCharType() || pointee->isVoidType());
        }
        if (!ok) return refuseDecl(param, "provider formal type differs from its contract");
      }
      // A declared formal may only be discarded: no other use is lowered.
      if (const Stmt *bodyStmt = fn->getBody()) {
        std::function<const DeclRefExpr *(const Stmt *)> stray = [&](const Stmt *n) -> const DeclRefExpr * {
          if (!n) return nullptr;
          if (const auto *cast = dyn_cast<CStyleCastExpr>(n); cast && cast->getCastKind() == CK_ToVoid)
            if (const auto *d = dyn_cast<DeclRefExpr>(cast->getSubExpr()->IgnoreParenImpCasts()))
              if (const auto *pv = dyn_cast<ParmVarDecl>(d->getDecl()); pv && pv->getFunctionScopeIndex() > 0)
                return nullptr;
          // M5: a byte source with a declared region, as the source of a memcpy call (lowered and
          // checked there): the call's other operands are still examined.
          if (const auto *call = dyn_cast<CallExpr>(n); call && call->getDirectCallee() &&
              ((call->getNumArgs() == 3 && call->getDirectCallee()->getBuiltinID() == Builtin::BImemcpy) ||
               (call->getNumArgs() == 4 && call->getDirectCallee()->getBuiltinID() == Builtin::BI__builtin___memcpy_chk)))
            if (const auto *src = dyn_cast<DeclRefExpr>(call->getArg(1)->IgnoreParenImpCasts()))
              if (const auto *pv = dyn_cast<ParmVarDecl>(src->getDecl());
                  pv && sources.count(pv->getFunctionScopeIndex()) && sources.at(pv->getFunctionScopeIndex()).length) {
                for (const auto *c : n->children())
                  if (c != call->getArg(1))
                    if (const auto *found = stray(c)) return found;
                return nullptr;
              }
          // L3c: an indirect call through the receiver's interface (lowered and checked there): its arguments
          // after the receiver may be declared formals.
          if (const auto *call = dyn_cast<CallExpr>(n); call && !call->getDirectCallee() && call->getNumArgs() >= 1)
            if (const auto *m = dyn_cast<MemberExpr>(call->getCallee()->IgnoreParenImpCasts()); m && m->isArrow())
              if (const auto *b = dyn_cast<DeclRefExpr>(m->getBase()->IgnoreParenImpCasts());
                  pathClause || (b && b->getDecl() == fn->getParamDecl(0))) {
                for (unsigned k = 1; k < call->getNumArgs(); ++k)
                  if (const auto *a = dyn_cast<DeclRefExpr>(call->getArg(k)->IgnoreParenImpCasts());
                      !a || !isa<ParmVarDecl>(a->getDecl()))
                    if (const auto *found = stray(call->getArg(k))) return found;
                return nullptr;
              }
          // M1: a direct call of a declared callee (lowered and checked there): its arguments after the first may be
          // declared formals.
          if (const auto *call = dyn_cast<CallExpr>(n); call && call->getDirectCallee() && call->getNumArgs() >= 1 &&
              std::any_of(directCallees.begin(), directCallees.end(), [&](const auto &dc) {
                return dc.function == call->getDirectCallee()->getCanonicalDecl(); })) {
            if (const auto *found = stray(call->getArg(0))) return found;
            for (unsigned k = 1; k < call->getNumArgs(); ++k)
              if (const auto *a = dyn_cast<DeclRefExpr>(call->getArg(k)->IgnoreParenImpCasts());
                  !a || !isa<ParmVarDecl>(a->getDecl()))
                if (const auto *found = stray(call->getArg(k))) return found;
            return nullptr;
          }
          // E2: a value formal as the value of a declared member write (its level checked where it is lowered)
          if (const auto *w = dyn_cast<BinaryOperator>(n); w && w->getOpcode() == BO_Assign)
            if (const auto *v = dyn_cast<DeclRefExpr>(w->getRHS()->IgnoreParenImpCasts()))
              if (const auto *pv = dyn_cast<ParmVarDecl>(v->getDecl()); pv && valueFormalSet.count(pv->getFunctionScopeIndex()))
                if (const auto *m = dyn_cast<MemberExpr>(w->getLHS()->IgnoreParens());
                    m && std::any_of(memberAccesses.begin(), memberAccesses.end(),
                                     [&](const auto &a) { return m->getMemberDecl() == a.member; }))
                  return stray(w->getLHS());
          if (const auto *d = dyn_cast<DeclRefExpr>(n))
            if (const auto *pv = dyn_cast<ParmVarDecl>(d->getDecl()); pv && pv->getFunctionScopeIndex() > 0 &&
                std::none_of(inputs.begin(), inputs.end(), [&](const auto &in) {
                  return in.first == pv->getFunctionScopeIndex() && in.second == "size"; }))
              return d;  // M2c: a `size` formal's uses are lowered as scalar operands (or refused there)
          for (const auto *c : n->children())
            if (const auto *found = stray(c)) return found;
          return nullptr;
        };
        if (const auto *use = stray(bodyStmt)) {
          const auto line = ctx.getSourceManager().getPresumedLoc(use->getExprLoc()).getLine();
          return refuseDecl(fn, ("provider formal " + use->getDecl()->getNameAsString() +
                                 " outside its admitted use (line " + std::to_string(line) + ")").c_str());
        }
      }
      // The container is named by its typedef or struct tag; exactly one complete definition.
      const RecordDecl *record = nullptr;
      QualType object;
      for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
        const RecordDecl *candidate = nullptr;
        QualType type;
        if (auto *td = dyn_cast<TypedefNameDecl>(d); td && td->getName() == *container) {
          type = td->getUnderlyingType();
          candidate = type->getAsRecordDecl();
        } else if (auto *rd = dyn_cast<RecordDecl>(d); rd && rd->getName() == *container &&
                   rd->isCompleteDefinition()) {
          candidate = rd;
          type = ctx.getCanonicalTagType(rd);
        }
        if (!candidate || !(candidate = candidate->getDefinition())) continue;
        if (record && record != candidate) return refuseDecl(fn, "ambiguous consumed container");
        record = candidate;
        object = type;
      }
      if (!record || !record->isStruct() || record->hasAttrs() || record->field_empty())
        return refuseDecl(fn, "unresolved consumed container");
      ConsumedRecord entry{static_cast<unsigned>(*receiver),record,object,nullptr,nullptr,nullptr,nullptr,*nullable,
                           static_cast<unsigned>(*alignment),container->str()};
      entry.direct = directRecord;
      if (clause->get("predicate")) {
        const auto text = clause->getString("predicate");
        const auto *body = dyn_cast_or_null<CompoundStmt>(fn->getBody());
        if (!text || text->empty() || text->size() > 512 || !directRecord || !constReceiver ||
            clause->getString("mode") != llvm::StringRef("shared") || !scalarResult || fn->getNumParams() != 1 ||
            !body || body->size() != 1 || !isa<ReturnStmt>(*body->body_begin()))
          return refuseDecl(fn, "unsupported field predicate profile");
        entry.predicate = text->str();
        rootNullable = text->starts_with("all,live,");
      }
      entry.constReceiver = constReceiver;
      for (auto *field : record->fields()) {
        if (first && field->getName() == *first) entry.firstMember = field;
        if (field->getName() == *descriptor) entry.descriptor = field;
        if (field->getName() == *owned) entry.owned = field;
        if (field->getName() == *extent) entry.extent = field;
      }
      // DC1 (E2d): the receiver formal designates the container record itself: its pointee is exactly the container's
      // record (canonical identity, not spelling); no first member is named or used.
      if (entry.direct && (entry.firstMember || base->getDefinition() != record->getDefinition()))
        return refuseDecl(fn, "direct receiver is not a pointer to the container record");
      // E2: the receiver's record is exactly the container's first member, at offset 0.
      if (!entry.direct)
      if (!entry.firstMember || *record->field_begin() != entry.firstMember || ctx.getFieldOffset(entry.firstMember) != 0 ||
          entry.firstMember->getType().hasQualifiers() ||
          !entry.firstMember->getType()->getAsRecordDecl() ||
          entry.firstMember->getType()->getAsRecordDecl()->getDefinition() != base->getDefinition())
        return refuseDecl(fn, "consumed receiver is not the container's first member");
      if (!entry.descriptor || !entry.owned || !entry.extent || entry.owned == entry.descriptor ||
          entry.extent->getType().hasQualifiers() || !ctx.hasSameType(entry.extent->getType(), ctx.getSizeType()) ||
          !entry.owned->getType()->isObjectPointerType() || entry.owned->getType().hasQualifiers() ||
          !entry.descriptor->getType()->isPointerType() || entry.descriptor->getType().hasQualifiers())
        return refuseDecl(fn, "consumed-record members differ from contract");
      if (*alignment % ctx.getTypeAlignInChars(object).getQuantity())
        return refuseDecl(fn, "entry alignment below the container's alignment");
      // Symbolic scalar entry values (M2b): each a declared, unqualified size_t member.
      const auto fieldNamed = [&](const llvm::json::Value &v) -> const FieldDecl * {
        const auto n = v.getAsString();
        if (!n) return nullptr;
        for (auto *field : record->fields())
          if (field->getName() == *n) return field;
        return nullptr;
      };
      if (scalarNames)
        for (const auto &x : *scalarNames) {
          const auto *field = fieldNamed(x);
          if (!field || field->getType().hasQualifiers() || !ctx.hasSameType(field->getType(), ctx.getSizeType()) ||
              field == entry.descriptor || field == entry.owned || field == entry.firstMember)
            return refuseDecl(fn, "entry scalar member differs from its contract");
          entry.scalars.push_back(field);
        }
      if (relationList)
        for (const auto &r : *relationList) {
          const auto *o = r.getAsObject();
          const auto *le = o ? o->getArray("le") : nullptr;
          if (!le || le->size() != 2) return refuseDecl(fn, "entry relation differs from its contract");
          ConsumedRecord::Relation rel{fieldNamed((*le)[0]), fieldNamed((*le)[1]),
                                       o->get("if_positive") ? fieldNamed(*o->get("if_positive")) : nullptr};
          const auto declared = [&](const FieldDecl *f) {
            return f && std::find(entry.scalars.begin(), entry.scalars.end(), f) != entry.scalars.end(); };
          if (!declared(rel.a) || !declared(rel.b) || rel.a == rel.b || (o->get("if_positive") && !declared(rel.ifPositive)))
            return refuseDecl(fn, "entry relation differs from its contract");
          entry.relations.push_back(rel);
        }
      // M4: exit relations, over declared scalars; the initialized-prefix member, a declared scalar.
      if (exitList)
        for (const auto &r : *exitList) {
          const auto *o = r.getAsObject();
          const auto *le = o ? o->getArray("le") : nullptr;
          if (!le || le->size() != 2 || o->size() != (o->get("if_positive") ? 2u : 1u))
            return refuseDecl(fn, "exit relation differs from its contract");
          ConsumedRecord::Relation rel{fieldNamed((*le)[0]), fieldNamed((*le)[1]),
                                       o->get("if_positive") ? fieldNamed(*o->get("if_positive")) : nullptr};
          const auto declared = [&](const FieldDecl *f) {
            return f && std::find(entry.scalars.begin(), entry.scalars.end(), f) != entry.scalars.end(); };
          const bool repeated = std::any_of(entry.exitRelations.begin(), entry.exitRelations.end(), [&](const auto &x) {
            return x.a == rel.a && x.b == rel.b && x.ifPositive == rel.ifPositive; });
          if (!declared(rel.a) || !declared(rel.b) || rel.a == rel.b || repeated ||
              (o->get("if_positive") && !declared(rel.ifPositive)))
            return refuseDecl(fn, "exit relation differs from its contract");
          entry.exitRelations.push_back(rel);
        }
      if ((exitList || initializedName) && !borrowing)
        return refuseDecl(fn, "exit obligations are declared only by a borrowed receiver");
      if (initializedName) {
        const auto *field = fieldNamed(llvm::json::Value(*initializedName));
        if (!field || std::find(entry.scalars.begin(), entry.scalars.end(), field) == entry.scalars.end())
          return refuseDecl(fn, "initialized-prefix member differs from its contract");
        entry.initialized = field;
      }
      // L3c: the interface clause {"slots": {FIELD: PROVIDER}}: every field of the first member's struct is a
      // function pointer bound to a distinct provider id; the receiver formal is stable (never assigned, its
      // address never taken), so every evaluation of it designates the same record.
      if (interfaceClause) {
        const auto *slotMap = interfaceClause->getObject("slots");
        const auto *table = entry.firstMember->getType()->getAsRecordDecl();
        std::set<int64_t> ids;
        if (!slotMap || interfaceClause->size() != 1u + (interfaceClause->get("providers") != nullptr) +
                                                       (interfaceClause->get("factory") != nullptr) || !table || !(table = table->getDefinition()) || table->field_empty())
          return refuseDecl(fn, "interface clause differs from its contract");
        for (auto *field : table->fields()) {
          const auto id = slotMap->getInteger(field->getName());
          if (!id || *id < 0 || !ids.insert(*id).second || field->isBitField() || field->getType().hasQualifiers() ||
              !field->getType()->isFunctionPointerType())
            return refuseDecl(fn, "interface slot differs from its contract");
          entry.interfaceSlots.push_back({field, static_cast<unsigned>(*id)});
        }
        if (slotMap->size() != entry.interfaceSlots.size()) return refuseDecl(fn, "interface clause names a non-slot");
        if (const Stmt *bodyStmt = fn->getBody()) {
          const auto *self = fn->getParamDecl(0);
          std::function<bool(const Stmt *)> unstable = [&](const Stmt *n) -> bool {
            if (!n) return false;
            if (const auto *b = dyn_cast<BinaryOperator>(n); b && b->isAssignmentOp())
              if (const auto *d = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParenImpCasts()); d && d->getDecl() == self)
                return true;
            if (const auto *u = dyn_cast<UnaryOperator>(n); u && (u->getOpcode() == UO_AddrOf || u->isIncrementDecrementOp()))
              if (const auto *d = dyn_cast<DeclRefExpr>(u->getSubExpr()->IgnoreParenImpCasts()); d && d->getDecl() == self)
                return true;
            for (const auto *c : n->children()) if (unstable(c)) return true;
            return false;
          };
          if (self->getType().isVolatileQualified() || unstable(bodyStmt))
            return refuseDecl(fn, "the receiver formal of an interface must be stable (never assigned, address never taken)");
        }
      }
      if (borrowing) entry.borrow = mode->str();
      entry.path = pathSteps;
      for (const auto &a : memberAccesses) entry.accesses.push_back(a);
      entry.imports = importedCalls;
      entry.directCalls = directCallees;
      entry.valueFormals = valueFormalSet;
      entry.rootNullable = rootNullable;
      entry.condition = entryCondition;  // S1-C
      if (interfaceClause && interfaceClause->getString("factory")) entry.factory = interfaceClause->getString("factory")->str();
      if (pathClause && !borrowing) return refuseDecl(fn, "an access-path receiver is borrowed, never consumed");
      entry.inputs = inputs;
      entry.sources = sources;
      entry.scalar = scalarResult;
      parameters.consumedRecord = entry;
      parameters.closedScalar = true;
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "scalar_function") {
      if (const auto *clause = o->getObject("parameter")) {
        auto ordinal = clause->getInteger("exclusive");
        const bool returnsVoid = clause->getString("return") == llvm::StringRef("void");
        if (auto member = clause->getString("consume_member")) {
          if (!checked || selected.empty() || clause->size() != 3 || !returnsVoid ||
              !ordinal || *ordinal < 0 || *ordinal >= fn->getNumParams() || fn->getNumParams() != 1 ||
              fn->getStorageClass() != SC_Static || !fn->getReturnType()->isVoidType()) return false;
          auto *receiver = fn->getParamDecl(*ordinal);
          if (!handle(receiver->getOriginalType())) return false;
          auto object = receiver->getType()->getPointeeType();
          auto *record = object->getAsRecordDecl();
          if (object.hasQualifiers() || !record || !(record = record->getDefinition()) ||
              !record->isStruct() || record->hasAttrs()) return false;
          for (auto *field : record->fields()) {
            if (field->getName() != *member) continue;
            if (field->hasAttrs() || field->isBitField() || field->getType().hasQualifiers() ||
                !field->getType()->isObjectPointerType()) return false;
            parameters.consumedMember = field;
          }
          if (!parameters.consumedMember) return refuseDecl(receiver,"unresolved owned member");
          parameters.exclusiveReceiver = receiver;
          if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
          continue;
        }
        if (!checked || selected.empty() || clause->size() != (returnsVoid ? 2u : 1u) || !ordinal ||
            fn->getNumParams() != 2 || *ordinal < 0 || *ordinal >= 2 ||
            fn->getStorageClass() != SC_Static || !ctx.hasSameType(fn->getReturnType(),returnsVoid ? ctx.VoidTy : ctx.IntTy))
          return false;
        parameters.exclusiveReceiver = fn->getParamDecl(*ordinal);
        if (!handle(parameters.exclusiveReceiver->getOriginalType()) ||
            !ctx.hasSameType(fn->getParamDecl(1-*ordinal)->getOriginalType(),ctx.IntTy) ||
            !effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
        continue;
      }
      if (*name != selected) return false;
      const auto *params = o->getArray("parameter");
      if (!checked || selected.empty() || !params || params->size() != fn->getNumParams() ||
          !ctx.hasSameType(fn->getReturnType(),ctx.IntTy)) return false;
      // Each formal of a closed caller must be a declared allocator descriptor.
      for (const auto &entry : *params) {
        const auto *formal = entry.getAsObject();
        const auto ordinal = formal ? formal->getInteger("allocator") : std::nullopt;
        if (!formal || formal->size() != 1 || !ordinal || *ordinal < 0 ||
            static_cast<uint64_t>(*ordinal) >= fn->getNumParams() ||
            std::count(parameters.allocatorParameters.begin(), parameters.allocatorParameters.end(), *ordinal) ||
            !handle(fn->getParamDecl(*ordinal)->getOriginalType()))
          return refuseDecl(fn, "closed caller formals must be distinct allocator descriptors");
        parameters.allocatorParameters.push_back(static_cast<unsigned>(*ordinal));
      }
      parameters.closedScalar = true;
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    if (*effect == "inspect_shared") {
      // The record is selected by the parameter declaration; member spelling
      // is resolved once, within that record. No ambient name lookup.
      const auto *projection = o->getObject("parameter");
      if (selected.empty() || !projection || projection->size() != 3 ||
          scalarSignatureType(ctx,fn->getReturnType()).empty()) return false;
      auto pos = projection->getInteger("source");
      auto member = projection->getString("member");
      auto fallback = projection->getInteger("on_null");
      if (!pos || *pos < 0 || static_cast<uint64_t>(*pos) >= fn->getNumParams() ||
          !member || !fallback ||
          (fn->getReturnType()->isUnsignedIntegerType() ?
              (*fallback < 0 || !llvm::isUIntN(ctx.getIntWidth(fn->getReturnType()), *fallback)) :
              !llvm::isIntN(ctx.getIntWidth(fn->getReturnType()), *fallback))) return false;
      auto *source = fn->getParamDecl(*pos);
      auto pointer = source->getOriginalType().getCanonicalType();
      if (!pointer->isPointerType() || pointer.hasQualifiers()) return false;
      auto object = pointer->getPointeeType();
      if (object.hasQualifiers() && object.getQualifiers() != ctx.IntTy.withConst().getQualifiers()) return false;
      auto *record = object->getAsRecordDecl();
      if (!record || !(record = record->getDefinition()) || !record->isStruct() ||
          record->hasAttrs()) return false;
      const FieldDecl *field = nullptr;
      for (auto *f : record->fields()) {
        if (f->getName() != *member) continue;
        if (!f->getIdentifier() || f->isBitField() || f->hasAttrs() ||
            !ctx.hasSameType(f->getType(), fn->getReturnType())) return false;
        field = f;
      }
      if (!field) return refuseDecl(source, "unresolved inspection field");
      parameters.inspection = ScalarInspection{source, field, *fallback};
      if (!effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
      continue;
    }
    auto &positions = parameters.consumes;
    auto add = [&](std::vector<unsigned> &out, std::optional<int64_t> pos) {
      if (!pos || *pos < 0 || static_cast<uint64_t>(*pos) >= fn->getNumParams()) return false;
      const auto type = fn->getParamDecl(*pos)->getOriginalType();
      const bool validPointer = (&out == &positions) ? consumeBase(type) : basePointer(type);
      if (!validPointer || std::count(positions.begin(),positions.end(),*pos) ||
          std::count(parameters.shared.begin(),parameters.shared.end(),*pos)) return false;
      out.push_back(*pos);
      return true;
    };
    if (auto *mixed = o->getObject("parameter")) {
      auto *own = mixed->getArray("consume"), *share = mixed->getArray("shared");
      if (mixed->size()!=2 || !own || !share || *effect != "consume") return false;
      for (const auto &v : *own) if (!add(positions,v.getAsInteger())) return false;
      for (const auto &v : *share) if (!add(parameters.shared,v.getAsInteger())) return false;
    } else if (auto *array = o->getArray("parameter")) {
      for (const auto &value : *array) if (!add(positions,value.getAsInteger())) return false;
    } else if (!add(positions,o->getInteger("parameter"))) return false;
    if (positions.empty() || !effects.emplace(fn->getCanonicalDecl(),parameters).second) return false;
    auto mark = [&](Decl *decl, llvm::StringRef tag) {
      decl->addAttr(AnnotateAttr::CreateImplicit(ctx, tag, nullptr, 0));
    };
    if (*effect == "consume" && fn->getReturnType()->isVoidType()) {
      mark(fn, checked ? "crust.verified" : "crust.trust.destroy");
      if (checked) {
        for (auto pos : positions) mark(fn->getParamDecl(pos), "crust.own");
        for (auto pos : parameters.shared) mark(fn->getParamDecl(pos), "crust.borrow");
      }
    } else if (*effect == "return_shared" && checked && positions.size() == 1) {
      mark(fn, "crust.verified");
      mark(fn, "crust.borrow");
      if (fn->getNumParams() > 1) mark(fn->getParamDecl(positions.front()), "crust.lifetime.source");
    } else return false;
  }
  return true;
}
using crust::source::FunctionContract;
using crust::source::ParameterEffect;
using crust::source::Evidence;
using Summaries = std::map<const FunctionDecl *, std::set<std::string>>;
struct Lower {
  ASTContext &ctx;
  const Summaries &summaries;
  const std::set<const FunctionDecl *> &returnDefinitions;
  Lower(ASTContext &context, const Summaries &verified, const std::set<const FunctionDecl *> &returns)
      : ctx(context), summaries(verified), returnDefinitions(returns) {}
  const BoundEffects *bound = nullptr;
  bool configured = false;
  Program program{{}, {Block{}}};
  std::map<const VarDecl *, unsigned> slots;
  // Allocator capabilities are immutable inputs and have no owning operations.
  std::map<const VarDecl *, unsigned> allocators;
  std::vector<FunctionContract> incomingOwners;
  std::vector<std::pair<unsigned,unsigned>> sharedFrames;
  const ScalarInspection *inspection = nullptr;
  const RecordDecl *integerRecord = nullptr;
  std::map<const VarDecl *,DefinitionSite> scalarLocals;
  // Record-typed destinations of instance acquisitions. Their layout is bound,
  // and the acquiring interface's declared alignment attached to the instance,
  // only when a member of the record is first accessed.
  struct TypedAcquisition { const RecordDecl *record; unsigned instance; std::optional<unsigned> alignment; std::string function; };
  std::map<const VarDecl *,std::vector<TypedAcquisition>> instanceRecords;
  struct LocalCallSite { DefinitionSite site; const FunctionDecl *provider; };
  std::vector<LocalCallSite> localCalls;
  // Provided only while lowering a relocatable configured translation unit.
  const FunctionDecl *externalDeclaration = nullptr;
  std::map<const FunctionDecl *,unsigned> externalEntries;
  bool inLocalProvider = false;
  unsigned heapFamily = 0;
  const VarDecl *storageReceiver = nullptr;
  const RecordDecl *storageRecord = nullptr;
  std::map<const FieldDecl *,unsigned> ownedFieldSlots;
  bool closedScalar() const { return program.scalarSignatureBits != 0; }

  // This closed profile admits direct calls to the standard allocation family.
  // Check every redeclaration before using the target int alignment guarantee.
  bool libraryCall(const CallExpr *c, unsigned id) const {
    auto *fn = c->getDirectCallee();
    auto *ref = dyn_cast<DeclRefExpr>(operand(c->getCallee()));
    if (!fn || !ref || ref->getDecl() != fn || fn->getBuiltinID() != id || fn->hasBody() ||
        fn->getFormalLinkage() != Linkage::External || fn->isVariadic()) return false;
    if (fn->getNumParams() != 1) return false;
    bool alloc = id == Builtin::BImalloc;
    if (!ctx.hasSameType(fn->getReturnType(),alloc ? ctx.VoidPtrTy : ctx.VoidTy) ||
        !ctx.hasSameType(fn->getParamDecl(0)->getOriginalType(),alloc ? ctx.getSizeType() : ctx.VoidPtrTy))
      return false;
    for (auto *decl : fn->redecls()) {
      if (!decl->getType()->getAs<FunctionProtoType>()) return false;
      for (auto *attr : decl->getAttrs()) {
        if (isa<AsmLabelAttr,AliasAttr,WeakAttr>(attr)) return false;
        if (attr->isImplicit() || isa<WarnUnusedResultAttr>(attr)) continue;
        if (const auto *size = dyn_cast<AllocSizeAttr>(attr); alloc && size &&
            size->getElemSizeParam().getASTIndex() == 0 && !size->getNumElemsParam().isValid()) continue;
        return false;
      }
    }
    return true;
  }
  bool bindIntegerLayout(const RecordDecl *record, QualType object, int64_t bytes) {
    if (!record || !record->isCompleteDefinition() || !record->isStruct() || record->hasAttrs() ||
        ctx.getCharWidth() != 8 || bytes <= 0 || bytes > UINT32_MAX)
      return fail(record ? record->getLocation() : SourceLocation(),"unsupported receiver record layout");
    integerRecord = record;
    IntegerRecordLayout layout{0,static_cast<unsigned>(bytes),
      static_cast<unsigned>(ctx.getTypeAlignInChars(object).getQuantity()),
      static_cast<unsigned>(ctx.getTypeAlignInChars(ctx.IntTy).getQuantity()),{},false,0,{}};
    // Members are signed or unsigned int/long/long long, or unqualified data
    // pointers. A record of only int members keeps the legacy integer_record form.
    bool uniform = true;
    for (auto *f : record->fields()) {
      const auto type = f->getType();
      // P5: in a consumed-record provider, nested record and array members stay outside
      // the modeled inventory. They carry no cell, evidence or authority, and no
      // access to them is admitted; only the record's extent and alignment cover them.
      // C9: enum and function-pointer members are unmodeled storage in the same way (no enum arithmetic, no
      // function-pointer semantics, no premise about their contents).
      if (allowUnmodeled && f->getIdentifier() && !f->isBitField() &&
          (type->isRecordType() || type->isArrayType() || type->isEnumeralType() || type->isFunctionPointerType())) {
        unmodeledMembers.insert(f);
        continue;
      }
      // Factory route: a nested struct of function pointers is flattened into
      // write-only designator members at their own offsets.
      if (flattenDesignators && f->getIdentifier() && !f->isBitField() && !f->hasAttrs() && designatorStruct(f)) {
        const auto *inner = f->getType()->getAsRecordDecl()->getDefinition();
        unsigned count = 0;
        for (const auto *g : inner->fields()) {
          designatorOrdinals[{f,g}] = static_cast<unsigned>(layout.members.size());
          const unsigned bits = static_cast<unsigned>(ctx.getTypeSize(g->getType()));
          layout.pointerBits = bits;
          layout.offsets.push_back((ctx.getFieldOffset(f) + ctx.getFieldOffset(g))/8);
          layout.members.push_back({"fn",bits,static_cast<unsigned>((ctx.getFieldOffset(f) + ctx.getFieldOffset(g))/8),
            static_cast<unsigned>(ctx.getTypeAlignInChars(g->getType()).getQuantity())});
          ++count;
        }
        flattenedMembers[f] = count;
        uniform = false;
        continue;
      }
      const bool descriptor = descriptorMember(f);
      const bool owned = ownedMembers.count(f) != 0;
      const bool pointer = descriptor || owned || dataPointerMember(f);
      const auto name = descriptor ? std::string("desc") : owned ? std::string("own") :
                        pointer ? std::string("ptr") : scalarSignatureType(ctx,type);
      if (!f->getIdentifier() || f->hasAttrs() || f->isBitField() || type.hasQualifiers() ||
          name.empty() || ctx.getFieldOffset(f)%8)
        return fail(f->getLocation(),"unsupported integer record member");
      const unsigned bits = static_cast<unsigned>(ctx.getTypeSize(type));
      uniform = uniform && name == "int";
      if (pointer) layout.pointerBits = bits;
      layout.offsets.push_back(ctx.getFieldOffset(f)/8);
      layout.members.push_back({name,bits,static_cast<unsigned>(ctx.getFieldOffset(f)/8),
        static_cast<unsigned>(ctx.getTypeAlignInChars(type).getQuantity())});
    }
    if (!uniform) {
      layout.typed = true;
      layout.pointerBits = static_cast<unsigned>(ctx.getTypeSize(ctx.VoidPtrTy));
      layout.intAlignment = 0;
      layout.offsets.clear();
    }
    if (externalDeclaration) {
      for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
        if (decl == record) break;
        if (auto *r = dyn_cast<RecordDecl>(decl); r && r->isCompleteDefinition() && !r->isImplicit())
          ++layout.record;
      }
    }
    program.integerRecord = layout;
    return true;
  }
  bool recordAllocation(const VarDecl *v) {
    auto *cast = dyn_cast_or_null<ImplicitCastExpr>(v->getInit());
    auto *c = cast && cast->getCastKind() == CK_BitCast ? dyn_cast<CallExpr>(cast->getSubExpr()) : nullptr;
    auto ptr = v->getType();
    auto *record = ptr->isPointerType() ? ptr->getPointeeType()->getAsRecordDecl() : nullptr;
    if (!c || !libraryCall(c,Builtin::BImalloc) || c->getNumArgs() != 1 || !record ||
        ptr.hasQualifiers() || ptr->getPointeeType().hasQualifiers() ||
        !(record = record->getDefinition()) || !record->isStruct() || record->hasAttrs() ||
        (integerRecord && integerRecord != record) || ctx.getCharWidth() != 8)
      return fail(v->getLocation(),"expected allocation of a complete ordinary integer record");
    auto *size = dyn_cast<UnaryExprOrTypeTraitExpr>(c->getArg(0));
    const auto *literal = dyn_cast<IntegerLiteral>(c->getArg(0));
    if (literal && (!ctx.hasSameType(literal->getType(),ctx.getSizeType()) ||
                    literal->getValue().isZero() || literal->getValue().getActiveBits() > 32))
      return fail(c->getExprLoc(),"unsupported literal allocation request");
    if (!literal && (!size || size->getKind() != UETT_SizeOf ||
        !ctx.hasSameType(size->getTypeOfArgument(),ptr->getPointeeType())))
      return fail(c->getExprLoc(),"allocation requires sizeof of the destination record type");
    if (size && !size->isArgumentType()) {
      auto *deref = dyn_cast<UnaryOperator>(size->getArgumentExpr()->IgnoreParens());
      if (!deref || deref->getOpcode()!=UO_Deref || binding(deref->getSubExpr()) != v)
        return fail(c->getExprLoc(),"unbound sizeof allocation operand");
    }
    auto object = ptr->getPointeeType();
    auto bytes = ctx.getTypeSizeInChars(object).getQuantity();
    if (bytes <= 0 || bytes > UINT32_MAX) return fail(v->getLocation(),"unsupported object extent");
    if (storageReceiver) return fail(v->getLocation(),"additional aggregate allocation is unsupported");
    const bool pointerFields = !record->field_empty() && std::all_of(record->field_begin(),record->field_end(),
        [](const FieldDecl *f) { return f->getIdentifier() && !f->hasAttrs() && !f->isBitField() &&
            !f->getType().hasQualifiers() && f->getType()->isPointerType(); });
    if (!integerRecord) {
      if (pointerFields) {
        // The layout alone establishes no child ownership. The assignment below
        // designates the destination of each executed acquisition.
        if (literal && literal->getValue().getZExtValue() < static_cast<uint64_t>(bytes))
          return fail(v->getLocation(),"insufficient storage for the receiver");
        storageReceiver = v;
        storageRecord = record;
      } else if (!bindIntegerLayout(record,object,bytes)) return false;
      heapFamily = program.slots.size();
      program.slots.push_back({"heap",Kind::Allocator});
      // A typed record needs its own alignment; malloc guarantees alignment for
      // every fundamental type, so an over-aligned record is refused. For an
      // all-int record this is the int alignment, as before.
      const bool typedRecord = !pointerFields && program.integerRecord && program.integerRecord->typed;
      if (typedRecord && ctx.getTypeAlignInChars(object) > ctx.toCharUnitsFromBits(ctx.getTargetInfo().getNewAlign()))
        return fail(v->getLocation(),"record alignment exceeds the allocation guarantee");
      program.allocatorAlignments[heapFamily] = (pointerFields || typedRecord ?
        std::max(ctx.getTypeAlignInChars(object),ctx.getTypeAlignInChars(ctx.IntTy)) : ctx.getTypeAlignInChars(ctx.IntTy)).getQuantity();
      program.sizeBits = ctx.getTypeSize(ctx.getSizeType());
      trust.insert("ISO C allocation family: fresh suitably aligned base of requested extent or null; free consumes that base");
    }
    unsigned dst = program.slots.size();
    slots.emplace(v,dst);
    program.slots.push_back({v->getNameAsString(),Kind::Owner});
    if (storageReceiver) {
      program.aggregate.emplace();
      program.aggregate->mode.reset();
      program.aggregate->root = dst;
      program.aggregate->allocator = heapFamily;
    }
    emitAllocation(dst,literal ? literal->getValue().getZExtValue() : static_cast<std::uint64_t>(bytes),
                   c->getExprLoc(),{});
    return true;
  }
  void emitAllocation(unsigned dst, uint64_t bytes, SourceLocation loc,
                      std::optional<OwnedFieldDestination> field) {
    unsigned key = program.slots.size();
    program.slots.push_back({"extent",Kind::Symbol});
    program.literals.push_back({key,bytes});
    unsigned next = fresh();
    auto& block = program.blocks[current];
    block.guard = Guard::TryAllocSized;
    block.slot = dst;
    block.allocator = heapFamily;
    block.extent = key;
    block.allocationField = field;
    block.line = line(loc);
    block.successors = {next,next};
    current = next;
  }
  // ---- Declaration-bound allocator instances (closed invocation) ----
  // Descriptor storage (a formal pointer's pointee or a local record) maps to an
  // allocator slot. `designation` is this lowerer's proposal of the instance each
  // descriptor designates; the verifier re-establishes it on every path.
  std::map<const VarDecl *, unsigned> descriptorSlots;
  std::map<const VarDecl *, std::optional<unsigned>> designation;
  std::vector<unsigned> declaredInstances;
  std::vector<const ParmVarDecl *> descriptorFormals; // Declaration order.
  const AllocatorPrimitive *primitive(const CallExpr *c, bool acquire) const {
    const auto *fn = c ? c->getDirectCallee() : nullptr;
    const auto *ref = c ? dyn_cast<DeclRefExpr>(operand(c->getCallee())) : nullptr;
    if (!fn || !ref || ref->getDecl() != fn || !bound) return nullptr;
    const auto found = bound->find(fn->getCanonicalDecl());
    if (found == bound->end() || !found->second.allocator || found->second.allocator->acquire != acquire ||
        found->second.allocator->resize || c->getNumArgs() != fn->getNumParams()) return nullptr;
    return &*found->second.allocator;
  }
  // M3: a call of a declared `allocator_resize` interface, possibly through an implicit pointer conversion.
  const CallExpr *resizeCall(const Expr *e) const {
    if (!e) return nullptr;
    e = e->IgnoreParens();
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_BitCast)
      e = cast->getSubExpr()->IgnoreParens();
    const auto *c = dyn_cast<CallExpr>(e);
    const auto *fn = c ? c->getDirectCallee() : nullptr;
    const auto *ref = c ? dyn_cast<DeclRefExpr>(operand(c->getCallee())) : nullptr;
    if (!fn || !ref || ref->getDecl() != fn || !bound) return nullptr;
    const auto found = bound->find(fn->getCanonicalDecl());
    if (found == bound->end() || !found->second.allocator || !found->second.allocator->resize ||
        c->getNumArgs() != fn->getNumParams()) return nullptr;
    return c;
  }
  const AllocatorPrimitive &resizePrimitive(const CallExpr *c) const {
    return *bound->at(c->getDirectCallee()->getCanonicalDecl()).allocator;
  }
  // M3: `T *x = resize(d, r->child, OLD, NEW);` in an exclusive borrowed receiver: the child's resize
  // (resize_child), x a fresh local owner. Both outcomes continue to the next block, where the
  // required next statement `if (!x) return K;` distinguishes them.
  const VarDecl *resizeResult = nullptr;
  bool resizeInto(const VarDecl *v, const CallExpr *c) {
    const auto &prim = resizePrimitive(c);
    const auto loc = c->getExprLoc();
    if (!consumedEntry || !consumedEntry->borrow || !providerArithmetic() || isa<ParmVarDecl>(v) ||
        !v->getType()->isObjectPointerType() || v->getType().hasQualifiers() ||
        v->getType()->getPointeeType().hasQualifiers())
      return fail(loc,"a resize result requires an unqualified local object pointer in an exclusive receiver with path arithmetic");
    const auto *d = evalDescriptor(c->getArg(prim.descriptor),prim.record);
    if (!d) return fail(loc,"unsupported allocator descriptor operand");
    const auto child = ownedChild(c->getArg(prim.base));
    if (!child) return fail(loc,"a resize base must be the receiver's owned member");
    const auto old = providerValue(c->getArg(prim.oldSize));
    const auto request = providerValue(c->getArg(prim.size));
    if (!old || !old->slot || !request || !request->slot)
      return fail(loc,"resize extents must be size_t values (members, formals or locals)");
    slots.emplace(v,static_cast<unsigned>(program.slots.size()));
    program.slots.push_back({v->getNameAsString(),Kind::Owner});
    const unsigned next = fresh();
    auto& block = program.blocks[current];
    block.guard = Guard::ResizeChild;
    block.slot = *child;
    block.destination = slots.at(v);
    block.allocator = descriptorSlots.at(d);
    block.extent = static_cast<unsigned>(old->value);
    block.request = static_cast<unsigned>(request->value);
    block.line = line(loc);
    block.successors = {next,next};
    current = next;
    resizeResult = v;
    if (prim.preservesPrefix) program.entryRecord->prefixPreserved = true;  // M4: R5, declared by the interface
    return true;
  }
  // M5: `memcpy(r->m + OFF, src, N);` (its result discarded) in an exclusive record provider with path
  // facts: m the receiver's owned child, a byte pointer (char, signed or unsigned char: C byte
  // arithmetic); OFF and N size_t values; src the byte-source formal with a declared region. Lowered as
  // the operand loads, the checked `value_add END OFF N` and `copy_bytes CHILD OFF N END SRC`.
  //   The C library's fortified form, `__builtin___memcpy_chk(D, S, N, __builtin_object_size(...))` (a
  //   system header's expansion of memcpy), is the same copy, or an abort that never returns when N
  //   exceeds the object size: its fourth operand is an unevaluated object-size query, so it changes no
  //   normal return.
  bool memcpyDeclaration(const CallExpr *c) const {
    const auto *fn = c->getDirectCallee();
    if (fn && fn->getBuiltinID() == Builtin::BI__builtin___memcpy_chk) {
      // Exactly the configured header's form: the object-size query of the same destination expression,
      // with type 0. Any other fortified form stays refused.
      const auto *size = c->getNumArgs() == 4 ? dyn_cast<CallExpr>(c->getArg(3)->IgnoreParenImpCasts()) : nullptr;
      if (!size || !size->getDirectCallee() || size->getDirectCallee()->getBuiltinID() != Builtin::BI__builtin_object_size ||
          size->getNumArgs() != 2 || !ctx.hasSameType(c->getType(), ctx.VoidPtrTy) ||
          !ctx.hasSameType(c->getArg(2)->getType(), ctx.getSizeType()))
        return false;
      const auto *type = dyn_cast<IntegerLiteral>(size->getArg(1)->IgnoreParenImpCasts());
      llvm::FoldingSetNodeID destination, queried;
      c->getArg(0)->IgnoreParenImpCasts()->Profile(destination, ctx, true);
      size->getArg(0)->IgnoreParenImpCasts()->Profile(queried, ctx, true);
      return type && type->getValue().isZero() && destination == queried;
    }
    const auto *ref = dyn_cast<DeclRefExpr>(operand(c->getCallee()));
    if (!fn || !ref || ref->getDecl() != fn || fn->getBuiltinID() != Builtin::BImemcpy || fn->hasBody() ||
        fn->getFormalLinkage() != Linkage::External || fn->isVariadic() || fn->getNumParams() != 3 ||
        c->getNumArgs() != 3) return false;
    return ctx.hasSameType(fn->getReturnType(), ctx.VoidPtrTy) &&
           ctx.hasSameType(fn->getParamDecl(0)->getOriginalType(), ctx.VoidPtrTy) &&
           ctx.hasSameType(fn->getParamDecl(1)->getOriginalType(), ctx.getPointerType(ctx.VoidTy.withConst())) &&
           ctx.hasSameType(fn->getParamDecl(2)->getOriginalType(), ctx.getSizeType());
  }
  // L3b/L3c: `E->f(E, a…)` with E the (stable) receiver formal and f a slot of its interface, no cast on the callee
  // or the receiver: an indirect call lowered to `dispatch`. Arguments after the receiver: a byte-source formal
  // (by its ordinal) or a size_t value (a scalar local); the current symbols are the members' entry symbols and
  // each scalar member gets one fresh symbol slot.
  // L3d: the access-path level an expression's value designates: 0 the formal's object, k the object the
  // k-th step's value designates. Only reads (an lvalue-to-rvalue load of the formal, of a path local, or of
  // the next step's member through an arrow) and, for an explicitly designated `void *` member, the implicit
  // conversion to a pointer to the designated type. Any other cast, any write or any other form is not a path.
  std::optional<unsigned> pathLevel(const Expr *e) const {
    if (!consumedEntry) return std::nullopt;
    const auto &steps = consumedEntry->path;
    e = e->IgnoreParens();
    if (const auto *call = dyn_cast<CallExpr>(e)) {
      // S1-B: a call of a bound accessor of step k on the level-k value: the level-(k+1) value
      const auto *f = call->getDirectCallee();
      for (size_t k = 0; f && k < steps.size(); ++k)
        if (steps[k].accessor && f->getCanonicalDecl() == steps[k].accessor->getCanonicalDecl() && call->getNumArgs() == 1) {
          const Expr *a = call->getArg(0)->IgnoreParens();
          if (const auto *noop = dyn_cast<ImplicitCastExpr>(a); noop && noop->getCastKind() == CK_NoOp)  // T * to const T *
            a = noop->getSubExpr();
          const auto l = pathLevel(a);
          return l && *l == k ? std::optional<unsigned>(k + 1) : std::nullopt;
        }
      return std::nullopt;
    }
    const auto *cast = dyn_cast<ImplicitCastExpr>(e);
    if (!cast) return std::nullopt;
    if (cast->getCastKind() == CK_BitCast) {
      // a designated `void *` member's value, converted to a pointer to the designated object type
      const auto *load = dyn_cast<ImplicitCastExpr>(cast->getSubExpr()->IgnoreParens());
      const auto *m = load && load->getCastKind() == CK_LValueToRValue ? dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
      if (!m) return std::nullopt;
      std::optional<unsigned> k;
      for (size_t j = 0; j < steps.size() && !k; ++j)
        if (const auto *b = chainBase(m, steps[j].within, steps[j].member))
          if (const auto l = pathLevel(b); l && *l == j) k = l;
      if (!k || *k >= steps.size() || m->getMemberDecl() != steps[*k].member || !steps[*k].explicitDesignation ||
          !cast->getType()->isPointerType() || !ctx.hasSameType(cast->getType()->getPointeeType(), steps[*k].target))
        return std::nullopt;
      return *k + 1;
    }
    if (cast->getCastKind() != CK_LValueToRValue) return std::nullopt;
    const Expr *sub = cast->getSubExpr()->IgnoreParens();
    if (const auto *d = dyn_cast<DeclRefExpr>(sub)) {
      if (d->getDecl() == consumedReceiver) return 0u;
      if (const auto *v = dyn_cast<VarDecl>(d->getDecl()); v && pathLocals.count(v)) return pathLocals.at(v);
      return std::nullopt;
    }
    if (const auto *m = dyn_cast<MemberExpr>(sub)) {
      for (size_t j = 0; j < steps.size(); ++j)
        if (const auto *b = chainBase(m, steps[j].within, steps[j].member))
          if (const auto k = pathLevel(b); k && *k == j && !steps[j].explicitDesignation) return *k + 1;
      return std::nullopt;
    }
    return std::nullopt;
  }
  // The receiver: the formal itself, or (L3d) the full access path's value.
  bool receiverExpr(const Expr *x) const {
    if (consumedEntry && !consumedEntry->path.empty()) {
      const auto k = pathLevel(x);
      return k && *k == consumedEntry->path.size();
    }
    const auto *r = dyn_cast<ImplicitCastExpr>(x->IgnoreParens());
    const auto *d = r && r->getCastKind() == CK_LValueToRValue ? dyn_cast<DeclRefExpr>(r->getSubExpr()->IgnoreParens()) : nullptr;
    return d && d->getDecl() == consumedReceiver;
  }
  std::optional<DispatchCall> receiverDispatch(const CallExpr *c) {
    const auto loc = c->getExprLoc();
    if (!consumedEntry || consumedEntry->interfaceSlots.empty() || c->getDirectCallee() || c->getNumArgs() < 1) {
      fail(loc, "unsupported indirect call: only a call through the receiver's own interface slot");
      return std::nullopt;
    }
    const auto *load = dyn_cast<ImplicitCastExpr>(c->getCallee()->IgnoreParens());
    const auto *m = load && load->getCastKind() == CK_LValueToRValue ? dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
    const auto receiverRef = [&](const Expr *x) { return receiverExpr(x); };
    const auto slot = m ? std::find_if(consumedEntry->interfaceSlots.begin(), consumedEntry->interfaceSlots.end(),
                                       [&](const auto &x) { return x.first == m->getMemberDecl(); })
                        : consumedEntry->interfaceSlots.end();
    if (!m || !m->isArrow() || !receiverRef(m->getBase()) || slot == consumedEntry->interfaceSlots.end() ||
        !receiverRef(c->getArg(0))) {
      fail(loc, "unsupported indirect call: the callee must be the receiver's own interface slot and the first argument the receiver");
      return std::nullopt;
    }
    DispatchCall d;
    d.slot = static_cast<unsigned>(ctx.getFieldOffset(slot->first) / ctx.getCharWidth());
    d.recv = consumedRoot;
    d.provider = slot->second;
    for (unsigned k = 1; k < c->getNumArgs(); ++k) {
      const auto *ref = dyn_cast<DeclRefExpr>(c->getArg(k)->IgnoreParenImpCasts());
      const auto *pv = ref ? dyn_cast<ParmVarDecl>(ref->getDecl()) : nullptr;
      if (pv && std::any_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(), [&](const auto &in) {
            return in.first == pv->getFunctionScopeIndex() && in.second == "byte_source"; })) {
        d.args.push_back(pv->getFunctionScopeIndex());
        d.argKinds.push_back('s');
        continue;
      }
      const auto v = providerValue(c->getArg(k));
      if (!v || !v->slot) {
        fail(c->getArg(k)->getExprLoc(), "unsupported dispatch argument: a byte-source formal or a size_t value");
        return std::nullopt;
      }
      d.args.push_back(static_cast<unsigned>(v->value));
      d.argKinds.push_back('v');
    }
    factsSlot();
    for (const auto *field : consumedEntry->scalars) {
      d.current.push_back(entrySymbols.at(field));
      d.fresh.push_back(static_cast<unsigned>(program.slots.size()));
      program.slots.push_back({field->getNameAsString() + "-after-call",Kind::Symbol});
    }
    // After the call the members hold the provider's results: their symbols are the fresh ones.
    for (size_t k = 0; k < consumedEntry->scalars.size(); ++k) entrySymbols[consumedEntry->scalars[k]] = d.fresh[k];
    return d;
  }
  // M1: the declared direct callee a call names, by canonical declaration.
  const ConsumedRecord::DirectCallee *directCallee(const CallExpr *c) const {
    const auto *f = c ? c->getDirectCallee() : nullptr;
    if (!f || !consumedEntry) return nullptr;
    for (const auto &dc : consumedEntry->directCalls)
      if (dc.function == f->getCanonicalDecl()) return &dc;
    return nullptr;
  }
  // M1: a direct call `g(x, a…)` of a declared callee, x the caller's access-path value at the declared level (the
  // receiver itself at the path's length): lowered as `call`, with the same arguments and scalar symbols as a dispatch.
  std::optional<DispatchCall> directDispatch(const CallExpr *c) {
    const auto loc = c->getExprLoc();
    const auto *dc = directCallee(c);
    if (!dc || c->getNumArgs() < 1 || !consumedEntry || consumedEntry->path.empty()) {
      fail(loc, "unsupported direct call: only a declared callee of an access-path caller");
      return std::nullopt;
    }
    const auto level = dc->level == consumedEntry->path.size() ? (receiverExpr(c->getArg(0)) ? std::optional<unsigned>(dc->level) : std::nullopt)
                                                               : pathLevel(c->getArg(0));
    if (!level || *level != dc->level) {
      fail(loc, "unsupported direct call: the first argument must be the access path's value at the declared level");
      return std::nullopt;
    }
    DispatchCall d;
    d.direct = true;
    d.nullable = dc->nullable;  // M1.2
    d.slot = 0;
    d.recv = consumedRoot;
    d.provider = dc->id;
    for (unsigned k = 1; k < c->getNumArgs(); ++k) {
      const auto *ref = dyn_cast<DeclRefExpr>(c->getArg(k)->IgnoreParenImpCasts());
      const auto *pv = ref ? dyn_cast<ParmVarDecl>(ref->getDecl()) : nullptr;
      if (pv && std::any_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(), [&](const auto &in) {
            return in.first == pv->getFunctionScopeIndex() && in.second == "byte_source"; })) {
        d.args.push_back(pv->getFunctionScopeIndex());
        d.argKinds.push_back('s');
        continue;
      }
      const auto v = providerValue(c->getArg(k));
      if (!v || !v->slot) {
        fail(c->getArg(k)->getExprLoc(), "unsupported direct-call argument: a byte-source formal or a size_t value");
        return std::nullopt;
      }
      d.args.push_back(static_cast<unsigned>(v->value));
      d.argKinds.push_back('v');
    }
    factsSlot();
    for (const auto *field : consumedEntry->scalars) {
      d.current.push_back(entrySymbols.at(field));
      d.fresh.push_back(static_cast<unsigned>(program.slots.size()));
      program.slots.push_back({field->getNameAsString() + "-after-call",Kind::Symbol});
    }
    for (size_t k = 0; k < consumedEntry->scalars.size(); ++k) entrySymbols[consumedEntry->scalars[k]] = d.fresh[k];
    return d;
  }
  bool dispatchStatement(const CallExpr *c) {
    auto d = directCallee(c) ? directDispatch(c) : receiverDispatch(c);
    if (!d) return false;
    const unsigned next = fresh();
    auto &block = program.blocks[current];
    block.guard = Guard::Dispatch;
    block.slot = d->recv;
    block.line = line(c->getExprLoc());
    block.dispatch = std::move(*d);
    block.successors = {next, next};
    current = next;
    return true;
  }
  bool copyInto(const CallExpr *c) {
    const auto loc = c->getExprLoc();
    if (!consumedEntry || !consumedEntry->borrow || *consumedEntry->borrow != "exclusive" || !providerArithmetic() ||
        !memcpyDeclaration(c))
      return fail(loc,"unsupported copy: memcpy into an exclusive receiver's owned member with path facts");
    // The destination: `r->m + OFF`, converted to void * (a bit cast only).
    const auto *toVoid = dyn_cast<ImplicitCastExpr>(c->getArg(0)->IgnoreParens());
    const auto *sum = toVoid && toVoid->getCastKind() == CK_BitCast ?
        dyn_cast<BinaryOperator>(toVoid->getSubExpr()->IgnoreParens()) : nullptr;
    if (!sum || sum->getOpcode() != BO_Add || !sum->getLHS()->getType()->isPointerType())
      return fail(loc,"unsupported copy destination: the owned member plus a size_t offset");
    const QualType pointee = sum->getLHS()->getType()->getPointeeType();
    if (!pointee->isCharType() || pointee.hasQualifiers() || ctx.getTypeSizeInChars(pointee).getQuantity() != 1)
      return fail(loc,"unsupported copy destination: byte arithmetic on a char pointer only");
    const auto child = ownedChild(sum->getLHS());
    if (!child) return fail(loc,"a copy destination must be the receiver's owned member");
    // The source: the byte-source formal with a declared region, converted to const void *.
    const auto *src = dyn_cast<DeclRefExpr>(c->getArg(1)->IgnoreParenImpCasts());
    const auto *pv = src ? dyn_cast<ParmVarDecl>(src->getDecl()) : nullptr;
    const auto source = pv ? consumedEntry->sources.find(pv->getFunctionScopeIndex()) : consumedEntry->sources.end();
    if (source == consumedEntry->sources.end() || !source->second.length ||
        std::none_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(), [&](const auto &in) {
          return in.first == pv->getFunctionScopeIndex() && in.second == "byte_source"; }))
      return fail(loc,"a copy source must be a byte-source formal with a declared region");
    // OFF, then N (left to right), then the checked end.
    const auto off = providerValue(sum->getRHS());
    if (!off || !off->slot) return fail(loc,"unsupported copy offset: a size_t value");
    const auto n = providerValue(c->getArg(2));
    if (!n || !n->slot) return fail(loc,"unsupported copy length: a size_t value");
    factsSlot();
    const auto end = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"copy-end",Kind::Extent});
    const auto symbol = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"copy-end-result",Kind::Symbol});
    emit(Op::ValueArith,end,symbol,loc);
    auto &sumOp = program.blocks[current].instructions.back();
    sumOp.arith = std::make_pair(std::make_pair(true,off->value), std::make_pair(true,n->value));
    sumOp.add = true;
    emit(Op::CopyBytes,*child,end,loc);
    auto &copy = program.blocks[current].instructions.back();
    copy.arith = std::make_pair(std::make_pair(true,off->value), std::make_pair(true,n->value));
    copy.literal = static_cast<std::int64_t>(pv->getFunctionScopeIndex());
    return true;
  }
  // The restricted failure shape: `if (!x) return K;` with no else, immediately after the resize.
  bool resizeFailureShape(const Stmt *s, const VarDecl *v) const {
    const auto *i = dyn_cast_or_null<IfStmt>(s);
    if (!i || i->getElse() || i->getInit() || i->getConditionVariable()) return false;
    const auto *neg = dyn_cast<UnaryOperator>(i->getCond()->IgnoreParens());
    if (!neg || neg->getOpcode() != UO_LNot || binding(neg->getSubExpr()) != v) return false;
    const Stmt *then = i->getThen();
    if (const auto *block = dyn_cast<CompoundStmt>(then)) {
      if (block->size() != 1) return false;
      then = block->body_front();
    }
    return isa<ReturnStmt>(then);
  }
  const AllocatorPrimitive *interfaceFor(const RecordDecl *record) const {
    if (!bound || !record) return nullptr;
    for (const auto &[fn,effects] : *bound)
      if (effects.allocator && effects.allocator->acquire && effects.allocator->record == record)
        return &*effects.allocator;
    return nullptr;
  }
  static const RecordDecl *descriptorRecord(QualType t) {
    const auto *record = t->getAsRecordDecl();
    return record ? record->getDefinition() : nullptr;
  }
  // The evaluated descriptor of an allocator call: a declared formal pointer, or
  // the address of a local descriptor. No other pointer value is admitted.
  const VarDecl *descriptorOperand(const Expr *e, const RecordDecl *record) const {
    e = operand(e);
    if (const auto *address = dyn_cast<UnaryOperator>(e); address && address->getOpcode() == UO_AddrOf) {
      const auto *local = binding(address->getSubExpr());
      return local && !isa<ParmVarDecl>(local) && descriptorSlots.count(local) &&
             descriptorRecord(local->getType()) == record ? local : nullptr;
    }
    const auto *formal = dyn_cast_or_null<ParmVarDecl>(binding(e));
    return formal && descriptorSlots.count(formal) &&
           descriptorRecord(formal->getType()->getPointeeType()) == record ? formal : nullptr;
  }
  // A descriptor-valued expression that is copied: `*formal` or a local descriptor.
  const VarDecl *descriptorValue(const Expr *e, const RecordDecl *record) const {
    e = operand(e);
    if (const auto *deref = dyn_cast<UnaryOperator>(e); deref && deref->getOpcode() == UO_Deref) {
      const auto *formal = dyn_cast_or_null<ParmVarDecl>(binding(deref->getSubExpr()));
      return formal && descriptorSlots.count(formal) &&
             descriptorRecord(formal->getType()->getPointeeType()) == record ? formal : nullptr;
    }
    const auto *local = binding(e);
    return local && !isa<ParmVarDecl>(local) && descriptorSlots.count(local) &&
           descriptorRecord(local->getType()) == record ? local : nullptr;
  }
  // Storage named by a descriptor-place expression: `local`, `local.m`, `*formal`, `formal->m`.
  const VarDecl *descriptorPlace(const Expr *e) const {
    e = e->IgnoreParens();
    if (const auto *member = dyn_cast<MemberExpr>(e)) {
      const auto *base = member->isArrow() ? dyn_cast_or_null<ParmVarDecl>(binding(member->getBase())) :
                                             binding(member->getBase());
      if (!base || base == consumedReceiver || !descriptorSlots.count(base) ||
          (member->isArrow() != isa<ParmVarDecl>(base))) return nullptr;
      return base;
    }
    if (const auto *deref = dyn_cast<UnaryOperator>(e); deref && deref->getOpcode() == UO_Deref) {
      const auto *formal = dyn_cast_or_null<ParmVarDecl>(binding(deref->getSubExpr()));
      return formal && descriptorSlots.count(formal) ? formal : nullptr;
    }
    const auto *local = binding(e);
    return local && !isa<ParmVarDecl>(local) && descriptorSlots.count(local) ? local : nullptr;
  }
  // ---- Descriptor members (D3b) ----
  // A record member whose type points to the descriptor record of a declared
  // allocator interface. Its authoritative representation is the descriptor
  // storage it references; it is never also an opaque pointer member.
  bool descriptorMember(const FieldDecl *field) const {
    const auto type = field->getType();
    return type->isPointerType() && interfaceFor(descriptorRecord(type->getPointeeType()));
  }
  std::map<std::pair<const VarDecl *,const FieldDecl *>,const VarDecl *> fieldReferences;
  std::map<const VarDecl *,const VarDecl *> descriptorAliases;
  // The descriptor storage an allocator operand evaluates to. A descriptor member
  // read emits the member load whose claimed storage the verifier checks.
  const VarDecl *evalDescriptor(const Expr *e, const RecordDecl *record) {
    const auto *plain = operand(e);
    if (const auto *member = dyn_cast<MemberExpr>(plain->IgnoreParenImpCasts()); member && member->isArrow()) {
      const auto *owner = binding(member->getBase());
      const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
      if (!owner || !slots.count(owner) || !field || !descriptorMember(field) ||
          descriptorRecord(field->getType()->getPointeeType()) != record || !bindInstanceRecord(member))
        return nullptr;
      const auto known = fieldReferences.find({owner,field});
      // Without a reaching store in program order the claim names the first
      // descriptor formal; both engines then refuse an uninitialized member.
      const VarDecl *storage = known != fieldReferences.end() ? known->second :
          (descriptorFormals.empty() ? nullptr : descriptorFormals.front());
      if (!storage) return nullptr;
      const auto loc = member->getExprLoc();
      const unsigned loan = program.slots.size();
      program.slots.push_back({"reader",Kind::Loan});
      emit(Op::Shared,slots.at(owner),loan,loc);
      emit(Op::LoadDescriptor,loan,descriptorSlots.at(storage),loc);
      program.blocks[current].instructions.back().projection = descriptorProjection(field);
      emit(Op::End,loan,0,loc);
      return storage;
    }
    if (const auto alias = descriptorAliases.find(binding(plain)); alias != descriptorAliases.end())
      return alias->second;
    return descriptorOperand(e,record);
  }
  IntProjection descriptorProjection(const FieldDecl *field) const {
    return {program.integerRecord ? program.integerRecord->record : 0, memberOrdinal(field), 0,
            ctx.getFieldOffset(field), "desc"};
  }
  bool mentionsOwner(const Stmt *s) const {
    if (!s) return false;
    if (const auto *ref = dyn_cast<DeclRefExpr>(s))
      if (const auto *v = dyn_cast<VarDecl>(ref->getDecl()); v && slots.count(v)) return true;
    for (const auto *child : s->children())
      if (mentionsOwner(child)) return true;
    return false;
  }
  // ---- Consumed-record provider entry (P1-P5) ----
  // The entry premises E1-E7 of the bound contract become the program's entry
  // inventory: premised descriptor storage (an instance), the record owner slot
  // with its captured extent and alignment, and the owned child related to the
  // extent member. Nothing is acquired; every entry resource must be discharged.
  const ConsumedRecord *consumedEntry = nullptr;
  const ParmVarDecl *consumedReceiver = nullptr;
  std::map<const VarDecl *, unsigned> pathLocals;  // L3d: single-assignment locals holding a path prefix's value
  // E2: a declared write `X->…member = value`, X a path object at the declared level.
  bool declaredWrite(const Expr *lhs) const {
    if (!consumedEntry) return false;
    const auto *m = dyn_cast<MemberExpr>(lhs->IgnoreParens());
    for (const auto &a : consumedEntry->accesses)
      if (const auto *b = a.write ? chainBase(m, a.within, a.member) : nullptr)
        if (const auto k = pathLevel(b); k && *k == a.level) return true;
    return false;
  }
  // S2: an unmodelled condition: built only from declared reads (through integer conversions), their comparisons
  // with integer constants or enumerators, imported calls of the declared path object, `!`, `&&` and `||`. Every
  // operand is free of side effects (reads; imports by their premise), so it is one nondeterministic choice.
  bool declaredRead(const Expr *e) const {
    const auto *m = dyn_cast<MemberExpr>(e->IgnoreParens());
    for (const auto &a : consumedEntry->accesses)
      if (const auto *b = !a.write ? chainBase(m, a.within, a.member) : nullptr)
        if (const auto k = pathLevel(b); k && *k == a.level) return true;
    return false;
  }
  bool importedCall(const Expr *e) const {
    const auto *call = dyn_cast<CallExpr>(e->IgnoreParens());
    const auto *callee = call ? call->getDirectCallee() : nullptr;
    if (!callee || call->getNumArgs() != 1) return false;
    for (const auto &imp : consumedEntry->imports)
      if (callee->getCanonicalDecl() == imp.function)
        if (const auto k = pathLevel(call->getArg(0)->IgnoreImplicit() == call->getArg(0) ? call->getArg(0)
                                                                                         : noOpStripped(call->getArg(0)));
            k && *k == imp.level)
          return true;
    return false;
  }
  static const Expr *noOpStripped(const Expr *e) {
    // the argument's qualification conversion to `const T *` (a no-op cast), then the path load
    if (const auto *c = dyn_cast<ImplicitCastExpr>(e); c && c->getCastKind() == CK_NoOp) return c->getSubExpr();
    return e;
  }
  bool unmodelledAtom(const Expr *e) const {
    e = e->IgnoreParens();
    if (const auto *c = dyn_cast<ImplicitCastExpr>(e);
        c && (c->getCastKind() == CK_LValueToRValue || c->getCastKind() == CK_IntegralCast ||
              c->getCastKind() == CK_IntegralToBoolean))
      return unmodelledAtom(c->getSubExpr());
    return declaredRead(e) || importedCall(e);
  }
  static bool constantOperand(const Expr *e) {
    e = e->IgnoreParenImpCasts();
    if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_Minus) e = u->getSubExpr()->IgnoreParenImpCasts();
    if (isa<IntegerLiteral>(e)) return true;
    const auto *d = dyn_cast<DeclRefExpr>(e);
    return d && isa<EnumConstantDecl>(d->getDecl());
  }
  bool unmodelledCondition(const Expr *e) const {
    if (!consumedEntry || (consumedEntry->imports.empty() &&
                           std::none_of(consumedEntry->accesses.begin(), consumedEntry->accesses.end(),
                                        [](const auto &a) { return !a.write; })))
      return false;
    e = e->IgnoreParens();
    if (const auto *c = dyn_cast<ImplicitCastExpr>(e); c && c->getCastKind() == CK_IntegralToBoolean)
      return unmodelledCondition(c->getSubExpr());
    if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot)
      return unmodelledCondition(u->getSubExpr());
    if (const auto *b = dyn_cast<BinaryOperator>(e)) {
      if (b->getOpcode() == BO_LOr || b->getOpcode() == BO_LAnd)
        return unmodelledCondition(b->getLHS()) && unmodelledCondition(b->getRHS());
      if (b->isComparisonOp())
        return (unmodelledAtom(b->getLHS()) && constantOperand(b->getRHS())) ||
               (constantOperand(b->getLHS()) && unmodelledAtom(b->getRHS()));
      return false;
    }
    return unmodelledAtom(e);
  }
  const VarDecl *consumedRecordVar = nullptr;
  unsigned consumedRoot = 0;
  bool allowUnmodeled = false;
  std::set<const FieldDecl *> unmodeledMembers;
  // A member's ordinal among the modeled members of its record (D1 layout order).
  unsigned memberOrdinal(const FieldDecl *field) const {
    unsigned n = 0;
    for (const auto *g : field->getParent()->fields()) {
      if (g == field) return n;
      if (const auto f = flattenedMembers.find(g); f != flattenedMembers.end()) n += f->second;
      else if (!unmodeledMembers.count(g)) ++n;
    }
    return n;
  }
  // ---- Exported-record construction (factory route) ----
  const ExportedRecord *exportEntry = nullptr;
  std::map<const VarDecl *,unsigned> valueLocals;            // scalar local -> value (extent) slot
  std::map<const FieldDecl *,unsigned> entrySymbols;          // entry scalar member -> its entry symbol (M2b)
  std::map<const ParmVarDecl *,unsigned> inputLocals;          // used `size` formal -> its scalar local (M2c)
  // M2c: path arithmetic is available in a record provider with entry scalars or a `size` formal.
  bool providerArithmetic() const {
    return consumedEntry && (!entrySymbols.empty() ||
      std::any_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(), [](const auto &in) { return in.second == "size"; }));
  }
  unsigned factsSlot() {
    if (!program.factsSlot) {
      program.factsSlot = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"path-facts",Kind::Facts});
    }
    return *program.factsSlot;
  }
  // A record provider's size_t operand (M2c): a nonnegative constant; a `size` formal; a value local;
  // a declared entry scalar member, read by a claim-checked value load; or a checked `+`/`-` of
  // operands, whose result is a fresh scalar local denoting a fresh symbol. Operands are lowered
  // left to right; nullopt: not such an operand.
  // A size_t constant operand of a record provider: an integer literal, possibly converted to size_t,
  // spanning the whole of size_t (SIZE_MAX included), unlike an extent literal.
  std::optional<uint64_t> providerConstant(const Expr *e) const {
    e = e->IgnoreParens();
    if (!ctx.hasSameType(e->getType(), ctx.getSizeType())) return std::nullopt;
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_IntegralCast)
      e = cast->getSubExpr()->IgnoreParens();
    const auto *literal = dyn_cast<IntegerLiteral>(e);
    // An integer literal is never negative (negation is a separate operator); its value is unsigned.
    if (!literal || literal->getValue().getActiveBits() > ctx.getTypeSize(ctx.getSizeType())) return std::nullopt;
    return literal->getValue().getZExtValue();
  }
  // M2c: a `size` formal's scalar local and fresh symbol, created once (and the facts slot).
  unsigned sizeFormalLocal(const ParmVarDecl *pv) {
    if (!inputLocals.count(pv)) {
      factsSlot();
      const auto local = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({pv->getNameAsString(),Kind::Extent});
      const auto symbol = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({pv->getNameAsString() + "-entry",Kind::Symbol});
      program.inputValues.push_back({pv->getFunctionScopeIndex(),local,symbol});
      inputLocals[pv] = local;
      valueLocals[pv] = local;
    }
    return inputLocals.at(pv);
  }
  std::optional<CompareOperand> providerValue(const Expr *e) {
    e = e->IgnoreParens();
    if (!ctx.hasSameType(e->getType(), ctx.getSizeType())) return std::nullopt;
    if (const auto c = providerConstant(e)) return CompareOperand{false,*c};
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_LValueToRValue) {
      const Expr *sub = cast->getSubExpr()->IgnoreParens();
      if (const auto *ref = dyn_cast<DeclRefExpr>(sub)) {
        if (const auto *pv = dyn_cast<ParmVarDecl>(ref->getDecl()); pv && consumedEntry &&
            std::any_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(), [&](const auto &in) {
              return in.first == pv->getFunctionScopeIndex() && in.second == "size"; })) {
          return CompareOperand{true,sizeFormalLocal(pv)};
        }
        if (const auto *v = dyn_cast<VarDecl>(ref->getDecl()); v && valueLocals.count(v))
          return CompareOperand{true,valueLocals.at(v)};
        return std::nullopt;
      }
      const auto *member = dyn_cast<MemberExpr>(sub);
      const auto *field = member ? dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
      if (!field || !member->isArrow() || binding(member->getBase()) != consumedRecordVar || !entrySymbols.count(field))
        return std::nullopt;
      const auto loc = member->getBeginLoc();
      const auto local = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({field->getNameAsString(),Kind::Extent});
      const unsigned loan = program.slots.size();
      program.slots.push_back({"reader",Kind::Loan});
      emit(Op::Shared,slots.at(consumedRecordVar),loan,loc);
      emit(Op::LoadValue,loan,local,loc);
      auto &i = program.blocks[current].instructions.back();
      i.projection = IntProjection{program.integerRecord->record,memberOrdinal(field),0,ctx.getFieldOffset(field),"value"};
      i.literal = entrySymbols.at(field);
      emit(Op::End,loan,0,loc);
      return CompareOperand{true,local};
    }
    if (const auto *b = dyn_cast<BinaryOperator>(e); b && (b->getOpcode() == BO_Add || b->getOpcode() == BO_Sub)) {
      const auto l = providerValue(b->getLHS());
      if (!l) return std::nullopt;
      const auto r = providerValue(b->getRHS());
      if (!r) return std::nullopt;
      factsSlot();
      const auto local = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"arith",Kind::Extent});
      const auto symbol = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"arith-result",Kind::Symbol});
      emit(Op::ValueArith,local,symbol,b->getBeginLoc());
      auto &i = program.blocks[current].instructions.back();
      i.arith = std::make_pair(std::make_pair(l->slot,l->value), std::make_pair(r->slot,r->value));
      i.add = b->getOpcode() == BO_Add;
      return CompareOperand{true,local};
    }
    if (const auto *b = dyn_cast<BinaryOperator>(e); b && (b->getOpcode() == BO_Mul || b->getOpcode() == BO_Div)) {
      // M2d: `a * K`, `K * a` (checked) and `a / K` (the exact quotient), K a positive constant.
      const bool mul = b->getOpcode() == BO_Mul;
      const Expr *operandExpr = b->getLHS();
      auto k = providerConstant(b->getRHS());
      if (mul && !k) {
        k = providerConstant(b->getLHS());
        operandExpr = b->getRHS();
      }
      if (!k || *k == 0) return std::nullopt;
      const auto a = providerValue(operandExpr);
      if (!a) return std::nullopt;
      factsSlot();
      const auto local = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"scale",Kind::Extent});
      const auto symbol = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"scale-result",Kind::Symbol});
      emit(Op::ValueScale,local,symbol,b->getBeginLoc());
      auto &i = program.blocks[current].instructions.back();
      i.arith = std::make_pair(std::make_pair(a->slot,a->value), std::make_pair(false,*k));
      i.mul = mul;
      return CompareOperand{true,local};
    }
    return std::nullopt;
  }
  // M4: `r->m += e;` with m a size_t entry scalar of the receiver record and e a size_t value (or a
  // nonnegative constant converted to size_t): exactly `r->m = r->m + e;`. The left operand is
  // evaluated once (its base is the receiver variable itself), read first, then e; the sum is the
  // checked addition (value_add, representability established or CR008), stored into m (value store).
  bool compoundAdd(const BinaryOperator *b, SourceLocation loc) {
    const auto *ca = dyn_cast<CompoundAssignOperator>(b);
    const auto *member = dyn_cast<MemberExpr>(b->getLHS()->IgnoreParens());
    const auto *field = member ? dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
    const auto *base = member ? dyn_cast<DeclRefExpr>(member->getBase()->IgnoreParenImpCasts()) : nullptr;
    const auto size = ctx.getSizeType();
    if (!ca || !member || !member->isArrow() || !field || !base || base->getDecl() != consumedRecordVar ||
        !entrySymbols.count(field) || !ctx.hasSameType(field->getType(), size) ||
        !ctx.hasSameType(ca->getComputationLHSType(), size) || !ctx.hasSameType(ca->getComputationResultType(), size))
      return fail(loc,"unsupported compound assignment (a size_t entry scalar member of the receiver, size_t arithmetic)");
    const Expr *rhs = b->getRHS();
    const Expr *written = rhs->IgnoreParenImpCasts();
    if (!ctx.hasSameType(written->getType(), size) && !isa<IntegerLiteral>(written))
      return fail(loc,"compound assignment operand is not a size_t value");
    if (!ctx.hasSameType(rhs->getType(), size)) return fail(loc,"compound assignment operand is not a size_t value");
    // The left operand's current value, by a claim-checked value load (as providerValue's member read).
    const auto local = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({field->getNameAsString(),Kind::Extent});
    const unsigned loan = program.slots.size();
    program.slots.push_back({"reader",Kind::Loan});
    emit(Op::Shared,slots.at(consumedRecordVar),loan,member->getBeginLoc());
    emit(Op::LoadValue,loan,local,member->getBeginLoc());
    auto &load = program.blocks[current].instructions.back();
    load.projection = IntProjection{program.integerRecord->record,memberOrdinal(field),0,ctx.getFieldOffset(field),"value"};
    load.literal = entrySymbols.at(field);
    emit(Op::End,loan,0,member->getBeginLoc());
    const auto r = providerValue(rhs);
    if (!r) return fail(loc,"unsupported compound assignment operand");
    factsSlot();
    const auto sum = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"arith",Kind::Extent});
    const auto symbol = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"arith-result",Kind::Symbol});
    emit(Op::ValueArith,sum,symbol,b->getBeginLoc());
    auto &arith = program.blocks[current].instructions.back();
    arith.arith = std::make_pair(std::make_pair(true,static_cast<std::uint64_t>(local)), std::make_pair(r->slot,r->value));
    arith.add = true;
    emit(Op::StoreValue,slots.at(consumedRecordVar),sum,loc);
    program.blocks[current].instructions.back().projection =
        IntProjection{program.integerRecord->record,memberOrdinal(field),0,ctx.getFieldOffset(field),"value"};
    return true;
  }
  // M2d: `x = value;` for a record provider's size_t local: the value's local is assigned to x
  // (value_set), or a constant defines x's fresh symbol (value_add x c:K c:0).
  bool providerAssign(unsigned target, const Expr *value, SourceLocation loc) {
    const auto v = providerValue(value);
    if (!v) return fail(loc,"unsupported scalar local assignment");
    return providerAssignOperand(target,*v,loc);
  }
  bool providerAssignOperand(unsigned target, const CompareOperand &operand, SourceLocation loc) {
    const auto *v = &operand;
    if (v->slot) {
      if (v->value == target) return true;  // x = x
      emit(Op::ValueSet,target,static_cast<unsigned>(v->value),loc);
      return true;
    }
    factsSlot();
    const auto symbol = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"constant",Kind::Symbol});
    emit(Op::ValueArith,target,symbol,loc);
    auto &i = program.blocks[current].instructions.back();
    i.arith = std::make_pair(std::make_pair(false,v->value), std::make_pair(false,std::uint64_t{0}));
    i.add = true;
    return true;
  }
  // A record provider's condition (M2c): a conjunction, a negation, or a size_t comparison whose
  // operands are provider values. nullopt: not such a condition (pointer tests are lowered as before).
  std::optional<bool> providerBranch(const Expr *predicate, unsigned yes, unsigned no) {
    const Expr *e = predicate->IgnoreParens();
    if (const auto *both = dyn_cast<BinaryOperator>(e); both && both->getOpcode() == BO_LAnd) {
      if (pendingMids.empty()) return fail(both->getExprLoc(),"unsupported conjunction position");
      const unsigned mid = pendingMids.front();
      pendingMids.erase(pendingMids.begin());
      if (!branchOn(both->getLHS(),mid,no)) return false;
      current = mid;
      return branchOn(both->getRHS(),yes,no);
    }
    bool negated = false;
    if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot) {
      e = u->getSubExpr()->IgnoreParens();
      negated = true;
    }
    const auto *cmp = dyn_cast<BinaryOperator>(e);
    if (!cmp || !cmp->isComparisonOp() || !ctx.hasSameType(cmp->getLHS()->getType(), ctx.getSizeType()) ||
        !ctx.hasSameType(cmp->getRHS()->getType(), ctx.getSizeType()))
      return std::nullopt;
    const auto l = providerValue(cmp->getLHS());
    if (!l) return fail(cmp->getExprLoc(),"unsupported scalar comparison operand");
    const auto r = providerValue(cmp->getRHS());
    if (!r) return fail(cmp->getExprLoc(),"unsupported scalar comparison operand");
    factsSlot();
    const auto op = cmp->getOpcode();
    const char *name = op == BO_GT ? "gt" : op == BO_GE ? "ge" : op == BO_LT ? "lt" : op == BO_LE ? "le" :
                       op == BO_EQ ? "eq" : "ne";
    auto &branch = program.blocks[current];
    branch.guard = Guard::Compare;
    branch.compare = CompareBranch{name,*l,*r};
    branch.line = line(cmp->getBeginLoc());
    branch.successors = negated ? std::vector<unsigned>{no,yes} : std::vector<unsigned>{yes,no};
    return true;
  }
  std::map<const FunctionDecl *,unsigned> designatorIds;     // stored static function -> designator id
  std::map<const FieldDecl *,unsigned> flattenedMembers;     // nested designator struct -> member count
  std::map<std::pair<const FieldDecl *,const FieldDecl *>,unsigned> designatorOrdinals;
  bool flattenDesignators = false;
  std::vector<unsigned> pendingMids;                         // preallocated conjunction blocks (forward flow)
  static unsigned conjunctions(const Expr *e) {
    const auto *b = dyn_cast<BinaryOperator>(e->IgnoreParens());
    return b && b->getOpcode() == BO_LAnd ? 1 + conjunctions(b->getLHS()) + conjunctions(b->getRHS()) : 0;
  }
  std::optional<unsigned> recordKey;                         // extent symbol of the exported record
  // A nested struct member all of whose members are unqualified function pointers.
  bool designatorStruct(const FieldDecl *f) const {
    const auto *r = f->getType()->getAsRecordDecl();
    if (!r || !(r = r->getDefinition()) || !r->isStruct() || r->hasAttrs() || r->field_empty() ||
        f->getType().hasQualifiers()) return false;
    for (const auto *g : r->fields())
      if (!g->getIdentifier() || g->isBitField() || g->hasAttrs() || g->getType().hasQualifiers() ||
          !g->getType()->isFunctionPointerType()) return false;
    return true;
  }
  // The scalar local an expression reads: `v` with v a value local.
  std::optional<unsigned> valueOperand(const Expr *e) const {
    const auto *load = dyn_cast<ImplicitCastExpr>(e->IgnoreParens());
    if (!load || load->getCastKind() != CK_LValueToRValue) return std::nullopt;
    const auto *ref = dyn_cast<DeclRefExpr>(load->getSubExpr()->IgnoreParens());
    const auto *v = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
    const auto found = v ? valueLocals.find(v) : valueLocals.end();
    if (found == valueLocals.end()) return std::nullopt;
    return found->second;
  }
  // A nonnegative integer constant converted to size_t: `n` or `(size_t)n`.
  std::optional<uint64_t> sizeConstant(const Expr *e) const {
    e = e->IgnoreParens();
    if (!ctx.hasSameType(e->getType(), ctx.getSizeType())) return std::nullopt;
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_IntegralCast)
      e = cast->getSubExpr()->IgnoreParens();
    const auto *literal = dyn_cast<IntegerLiteral>(e);
    if (!literal || literal->getValue().getActiveBits() > 63) return std::nullopt;
    return literal->getValue().getZExtValue();
  }
  unsigned literalSymbol(uint64_t bytes) {
    const unsigned key = program.slots.size();
    program.slots.push_back({"extent",Kind::Symbol});
    program.literals.push_back({key,bytes});
    return key;
  }
  bool bindExported(const FunctionDecl *fn, const ExportedRecord &e) {
    exportEntry = &e;
    flattenDesignators = true;
    const auto *formal = fn->getParamDecl(e.allocator);
    const auto *record = descriptorRecord(formal->getType()->getPointeeType());
    if (!interfaceFor(record)) return fail(formal->getLocation(),"descriptor formal has no declared allocator interface");
    const auto slot = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({formal->getNameAsString(),Kind::Allocator});
    program.allocatorInstances.insert(slot);
    descriptorSlots.emplace(formal,slot);
    descriptorFormals.push_back(formal);
    designation[formal] = slot;
    declaredInstances.push_back(slot);
    program.sizeBits = ctx.getTypeSize(ctx.getSizeType());
    program.pointerResult = true;
    const auto prefix = fn->getNameAsString() + ".";
    trust.insert(prefix + formal->getNameAsString() + "=crust.allocator.instance " +
                 formal->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy()) +
                 ": valid descriptor; its instance and context stay live and are not modified by other agents during the invocation");
    for (unsigned d : e.discarded)
      trust.insert(prefix + fn->getParamDecl(d)->getNameAsString() + "=crust.factory.discarded: any value; only discarded "
                   "by a void cast, and no access, validity or ownership is derived from it");
    if (e.input)
      trust.insert(prefix + fn->getParamDecl(*e.input)->getNameAsString() + "=crust.factory.converted-input: the conversion "
                   "of this pointer to size_t is implementation-defined (C11 6.3.2.3p6); on the configured target it yields "
                   "a " + std::to_string(program.sizeBits) + "-bit value, every value of which is treated as possible; no "
                   "validity, dereference authority, ownership or provenance is derived from it");
    allocatorTrust();
    return true;
  }
  // M3/M4: the resize interface's premise row: R1-R4 (and R5 when declared), published allocator
  // obligations, assumed.
  static std::string resizeTrust(const AllocatorPrimitive &a) {
    const auto n = [](unsigned k) { return std::to_string(k); };
    return "=crust.allocator.resize: for the live base (formal " + n(a.base) + ") from the instance designated by "
           "formal " + n(a.descriptor) + ", with its exact current extent (formal " + n(a.oldSize) + ") and a positive "
           "request (formal " + n(a.size) + "): failure returns null and leaves the base allocated, unchanged and the "
           "caller's (R1); success ends the base's allocation, even at the same address (R2), and returns a fresh base "
           "from the same instance (R3) of at least the requested extent (R4)" +
           (a.preservesPrefix ? "; its first min(formal " + n(a.oldSize) + ", formal " + n(a.size) +
                                ") bytes hold the base's contents there (R5)"
                              : std::string("; no contents are assumed preserved")) +
           "; published allocator obligations, assumed, not verified of any allocator";
  }
  void allocatorTrust() {
    for (const auto &[callee,effects] : *bound)
      if (effects.allocator)
        trust.insert(callee->getNameAsString() + (effects.allocator->resize ? resizeTrust(*effects.allocator) :
          effects.allocator->acquire ?
          "=crust.allocator.acquire: from the instance designated by formal " + std::to_string(effects.allocator->descriptor) +
          ", a fresh base of exactly the requested extent (formal " + std::to_string(effects.allocator->size) + ") or null" +
          (effects.allocator->copyPreservesInstance ? "; a whole-descriptor copy designates the same instance" : "; copies designate no instance") :
          "=crust.allocator.release: consumes the live base (formal " + std::to_string(effects.allocator->base) +
          ") acquired from the instance designated by formal " + std::to_string(effects.allocator->descriptor) +
          " with its captured extent (formal " + std::to_string(effects.allocator->size) + ")"));
  }
  bool bindConsumed(const FunctionDecl *fn, const ConsumedRecord &e) {
    const auto *formal = fn->getParamDecl(e.receiver);
    if (!interfaceFor(descriptorRecord(e.descriptor->getType()->getPointeeType())))
      return fail(e.descriptor->getLocation(),"entry descriptor member has no declared allocator interface");
    if (ownedMembers.size() || program.integerRecord || program.aggregate)
      return fail(fn->getLocation(),"consumed record combined with another record");
    consumedEntry = &e;
    consumedReceiver = formal;
    const auto storage = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({e.descriptor->getNameAsString() + "-storage",Kind::Allocator});
    program.allocatorInstances.insert(storage);
    // The receiver formal keys the premised storage in the descriptor tables; it is
    // never itself a descriptor operand or place (descriptorPlace refuses it).
    descriptorSlots.emplace(formal,storage);
    designation[formal] = storage;
    declaredInstances.push_back(storage);
    consumedRoot = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({formal->getNameAsString(),Kind::Owner});
    if (e.direct) {
      // DC1: the receiver formal is the premised record itself (as the embedded route's downcast local is).
      slots.emplace(formal,consumedRoot);
      instanceRecords[formal].push_back({e.container,storage,std::nullopt,""});
      fieldReferences[{formal,e.descriptor}] = formal;
      consumedRecordVar = formal;
    }
    const auto bytes = static_cast<uint64_t>(ctx.getTypeSizeInChars(e.containerType).getQuantity());
    const auto key = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({"extent",Kind::Symbol});
    program.literals.push_back({key,bytes});
    program.sizeBits = ctx.getTypeSize(ctx.getSizeType());
    ownedMembers.insert(e.owned);
    allowUnmodeled = true;
    if (!bindIntegerLayout(e.container,e.containerType,static_cast<int64_t>(bytes))) return false;
    if (unmodeledMembers.count(e.descriptor) || unmodeledMembers.count(e.owned) || unmodeledMembers.count(e.extent))
      return fail(fn->getLocation(),"consumed-record member outside the modeled layout");
    const auto child = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({e.owned->getNameAsString(),Kind::Owner});
    ownedChildSlots[e.owned] = child;
    program.ownedFields[child] = {program.integerRecord->record,memberOrdinal(e.owned)};
    AggregateResult shape;
    shape.root = consumedRoot;
    shape.allocator = storage;
    shape.fields = {child};
    shape.mode = PackageMode::Consume;
    program.aggregate = shape;
    program.voidResult = !e.scalar;
    program.providerInputs = e.inputs;
    for (const auto &[ordinal, kind] : e.inputs) {
      const auto head = fn->getNameAsString() + "." + fn->getParamDecl(ordinal)->getNameAsString() + "=crust.provider.";
      const auto source = e.sources.find(ordinal);
      if (source == e.sources.end()) {
        // A size formal's description says how it is used: discarded (or unused), the historical wording,
        // unchanged; or used, as a scalar operand of the lowered operations (checked arithmetic, comparisons,
        // copy lengths) or as an argument of a dispatch to a verified provider. Neither adds an assumption.
        const ParmVarDecl *formal = fn->getParamDecl(ordinal);
        std::function<bool(const Stmt *)> used = [&](const Stmt *n) -> bool {
          if (!n) return false;
          if (const auto *cast = dyn_cast<CStyleCastExpr>(n); cast && cast->getCastKind() == CK_ToVoid) return false;
          if (const auto *d = dyn_cast<DeclRefExpr>(n); d && d->getDecl() == formal) return true;
          for (const auto *c : n->children()) if (used(c)) return true;
          return false;
        };
        if (kind == "size" && used(fn->getBody()))
          trust.insert(head + "size: any size_t value; no bound is assumed; used only as lowered: a scalar operand "
                              "(checked arithmetic, comparisons, copy lengths) or an argument passed to a verified "
                              "provider; no property of its value is assumed beyond its type");
        else
          trust.insert(head + (kind == "size" ? "size: any size_t value; no bound is assumed"
                                              : "byte_source: any pointer value; no ownership, initialization, accessible "
                                                "extent, non-aliasing or length is assumed") +
                       "; not used, except discarded");
        continue;
      }
      // M5: each declared premise a separate trusted caller premise, from the contract; none is
      // established here, and none is inferred from a scalar formal's value.
      const auto &premise = source->second;
      const std::string trusted = "; a trusted caller premise declared in the contract, not established here";
      if (premise.length) {
        const auto lengthName = fn->getParamDecl(*premise.length)->getNameAsString();
        trust.insert(head + "byte_source.region: a readable region of at least " + lengthName + " bytes (the value of "
                     "formal " + lengthName + " at entry)" + trusted + "; formal " + lengthName +
                     " alone establishes no region");
        trust.insert(head + "byte_source.initialized: the first " + lengthName + " bytes of that region are "
                     "initialized at entry" + trusted);
        trust.insert(head + "byte_source.lifetime: the region stays valid throughout the invocation, including "
                     "across any reallocation of the receiver's owned child; it depends on no allocation lifetime of "
                     "the receiver" + trusted);
        program.sourceRegions[ordinal] = *premise.length;
        // The length formal's scalar local and symbol (input_value), bound once.
        const FunctionDecl *def = fn->getDefinition() ? fn->getDefinition() : fn;
        sizeFormalLocal(def->getParamDecl(*premise.length));
      }
      if (premise.disjoint) {
        trust.insert(head + "byte_source.disjoint: the region does not overlap the receiver's record or its owned "
                     "child in any of their lifetimes" + trusted);
        program.sourceDisjoint.insert(ordinal);
      }
      if (premise.unshared) {
        trust.insert(head + "byte_source.unshared: no write to the region interferes during the invocation" + trusted);
        program.sourceUnshared.insert(ordinal);
      }
    }
    if (e.borrow) {  // the receiver is lent: every return gives it back (aggregate_borrow)
      program.borrowShape = true;
      program.receiver = *e.borrow == "shared" ? ReceiverMode::Shared : ReceiverMode::Exclusive;
      program.entryRootNullable = e.rootNullable;  // L3d
    }
    EntryRecord entry{consumedRoot,storage,key,e.alignment};
    entry.descriptor = std::make_pair(memberOrdinal(e.descriptor),storage);
    entry.child = EntryChild{child,memberOrdinal(e.extent),e.nullable};
    // Symbolic scalar entry values (M2b): one fresh symbol slot per declared member.
    for (const auto *field : e.scalars) {
      if (unmodeledMembers.count(field)) return fail(fn->getLocation(),"entry scalar member outside the modeled layout");
      const auto symbol = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({field->getNameAsString() + "-entry",Kind::Symbol});
      entry.scalars.push_back({memberOrdinal(field),symbol});
      entrySymbols[field] = symbol;
    }
    for (const auto &r : e.relations)
      entry.relations.push_back({memberOrdinal(r.a),memberOrdinal(r.b),
                                 r.ifPositive ? std::optional<unsigned>(memberOrdinal(r.ifPositive)) : std::nullopt});
    // M4: declared exit obligations (they need the path facts at every return).
    for (const auto &r : e.exitRelations)
      entry.exitRelations.push_back({memberOrdinal(r.a),memberOrdinal(r.b),
                                     r.ifPositive ? std::optional<unsigned>(memberOrdinal(r.ifPositive)) : std::nullopt});
    if (e.initialized) entry.initialized = memberOrdinal(e.initialized);
    program.entryRecord = entry;
    if (!e.interfaceSlots.empty()) {
      // L3c: the table is the first member's configured bytes; each slot at its configured byte offset.
      const auto tableBytes = static_cast<unsigned>(ctx.getTypeSizeInChars(e.firstMember->getType()).getQuantity());
      program.interfaceTable = std::make_pair(0u, tableBytes);
      std::vector<std::pair<unsigned,unsigned>> slots;
      for (const auto &[field, id] : e.interfaceSlots)
        slots.emplace_back(static_cast<unsigned>(ctx.getFieldOffset(field) / ctx.getCharWidth()), id);
      program.entryInterface = slots;
      factsSlot();
    }
    if (!e.exitRelations.empty() || e.initialized) factsSlot();
    const auto &type = e.name;
    const auto prefix = fn->getNameAsString() + "." + formal->getNameAsString() + "=crust.entry.";
    // Structured premise keys only: the receipt text is derived from the contract's
    // entry object (src/contracts/entry_premises.py), which requires exactly these keys.
    if (e.direct) {
      if (!e.predicate.empty()) trust.insert(prefix + "E13 predicate=" + e.predicate);
      // DC1/DC2: the direct premises (E1d, E2d, E4d): storage of one complete record, not an allocation; the receiver
      // is the record; only the owned child is premised from the descriptor's instance (DirectRecord.lean).
      trust.insert(prefix + "E1d record=" + type + " extent=" + std::to_string(bytes) +
                   " alignment=" + std::to_string(e.alignment));
      trust.insert(prefix + std::string("E2d receiver=direct") + (e.constReceiver ? " const" : ""));
      trust.insert(prefix + (e.borrow ? "E3 loan mode=" + *e.borrow : std::string("E3 transfer")));
      trust.insert(prefix + "E4d descriptor=" + e.descriptor->getNameAsString());
    } else {
    trust.insert(prefix + "E1 record=" + type + " extent=" + std::to_string(bytes) +
                 " alignment=" + std::to_string(e.alignment));
    trust.insert(prefix + "E2 first_member=" + e.firstMember->getNameAsString());
    trust.insert(prefix + (e.borrow ? "E3 loan mode=" + *e.borrow : std::string("E3 transfer")));
    trust.insert(prefix + "E4 descriptor=" + e.descriptor->getNameAsString());
    }
    trust.insert(prefix + "E5 owned=" + e.owned->getNameAsString() + " nullable=" + (e.nullable ? "1" : "0"));
    trust.insert(prefix + "E6 owned=" + e.owned->getNameAsString() + " extent=" + e.extent->getNameAsString());
    trust.insert(prefix + "E7 loans=none");
    if (!e.scalars.empty()) {
      std::string names;
      for (const auto *field : e.scalars) names += (names.empty() ? "" : ",") + field->getNameAsString();
      trust.insert(prefix + "E8 scalars=" + names);
    }
    for (const auto &r : e.relations)
      trust.insert(prefix + "E9 " + (r.ifPositive ? r.ifPositive->getNameAsString() + ">0=>" : std::string()) +
                   r.a->getNameAsString() + "<=" + r.b->getNameAsString());
    if (e.initialized) trust.insert(prefix + "E10 initialized=" + e.initialized->getNameAsString());
    if (!e.interfaceSlots.empty()) {
      std::vector<std::pair<std::string, unsigned>> byName;
      for (const auto &[field, id] : e.interfaceSlots) byName.emplace_back(field->getNameAsString(), id);
      std::sort(byName.begin(), byName.end());
      std::string slots;
      for (const auto &[name, id] : byName) slots += (slots.empty() ? "" : ",") + name + ":" + std::to_string(id);
      trust.insert(prefix + "E11 interface=" + slots);
    }
    if (!e.factory.empty()) trust.insert(prefix + "E12 factory=" + e.factory);
    if (!e.path.empty()) {
      // L3d: the access path's premises, one row per dereference, and the separate identity,
      // interference and temporal rows (src/contracts/entry_premises.py renders them).
      trust.insert(prefix + "P0 root");
      for (size_t k = 0; k < e.path.size(); ++k)
        trust.insert(prefix + "P" + std::to_string(k + 1) + " member=" + dottedMember(e.path[k].within, e.path[k].member) +
                     (e.path[k].explicitDesignation ? " designates=" + e.path[k].designation : std::string()) +
                     (e.path[k].accessor ? " accessor=" + e.path[k].accessor->getNameAsString() : std::string()));  // S1-B
      trust.insert(prefix + "P" + std::to_string(e.path.size() + 1) + " receiver nullable=" + (e.rootNullable ? "1" : "0"));
      if (e.condition && e.condition->null)  // S1-C: a null entry condition is its own premise (a non-null one is P1)
        trust.insert(prefix + "Q1 condition member=" + e.condition->member->getNameAsString() + " designates=" +
                     e.condition->designation + " accessor=" + e.condition->accessor->getNameAsString() + " null=1");
      for (const auto &a : e.accesses)  // E2: each declared member write (its premise row W)
        if (a.write) trust.insert(prefix + "W" + std::to_string(a.level) + " write=" + dottedMember(a.within, a.member));
      for (const auto &c : e.imports)  // S2: each imported read-only call (its premise row C)
        trust.insert(prefix + "C" + std::to_string(c.level) + " import=" + c.function->getNameAsString());
      trust.insert(prefix + "I1 identity");
      trust.insert(prefix + "N1 interference");
      trust.insert(prefix + "T1 temporal");
    }
    allocatorTrust();
    return true;
  }
  bool bindDescriptors(const FunctionDecl *fn) {
    const auto entry = bound ? bound->find(fn->getCanonicalDecl()) : BoundEffects::const_iterator{};
    if (bound && entry != bound->end() && entry->second.consumedRecord)
      return bindConsumed(fn,*entry->second.consumedRecord);
    if (bound && entry != bound->end() && entry->second.exportedRecord)
      return bindExported(fn,*entry->second.exportedRecord);
    if (!bound || entry == bound->end() || entry->second.allocatorParameters.empty()) return true;
    for (unsigned ordinal : entry->second.allocatorParameters) {
      const auto *formal = fn->getParamDecl(ordinal);
      const auto *record = descriptorRecord(formal->getType()->getPointeeType());
      if (!interfaceFor(record)) return fail(formal->getLocation(),"descriptor formal has no declared allocator interface");
      const auto slot = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({formal->getNameAsString(),Kind::Allocator});
      program.allocatorInstances.insert(slot);
      descriptorSlots.emplace(formal,slot);
      descriptorFormals.push_back(formal);
      designation[formal] = slot;
      declaredInstances.push_back(slot);
      trust.insert(fn->getNameAsString() + "." + formal->getNameAsString() + "=crust.allocator.instance " +
                   formal->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy()) +
                   ": valid descriptor; its instance and context stay live and are not modified by other agents during the invocation");
    }
    program.sizeBits = ctx.getTypeSize(ctx.getSizeType());
    for (const auto &[callee,effects] : *bound)
      if (effects.allocator)
        trust.insert(callee->getNameAsString() + (effects.allocator->resize ? resizeTrust(*effects.allocator) :
          effects.allocator->acquire ?
          "=crust.allocator.acquire: from the instance designated by formal " + std::to_string(effects.allocator->descriptor) +
          ", a fresh base of exactly the requested extent (formal " + std::to_string(effects.allocator->size) + ") or null" +
          (effects.allocator->copyPreservesInstance ? "; a whole-descriptor copy designates the same instance" : "; copies designate no instance") :
          "=crust.allocator.release: consumes the live base (formal " + std::to_string(effects.allocator->base) +
          ") acquired from the instance designated by formal " + std::to_string(effects.allocator->descriptor) +
          " with its captured extent (formal " + std::to_string(effects.allocator->size) + ")"));
    return true;
  }
  std::optional<uint64_t> sizeLiteral(const Expr *e) {
    e = e->IgnoreParens();
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_IntegralCast)
      e = cast->getSubExpr()->IgnoreParens();
    if (const auto *size = dyn_cast<UnaryExprOrTypeTraitExpr>(e)) return sizeofExtent(size);
    const auto *literal = dyn_cast<IntegerLiteral>(e);
    if (!literal || literal->getValue().isZero() || literal->getValue().getActiveBits() > 31) return std::nullopt;
    return literal->getValue().getZExtValue();
  }
  // `sizeof(T)` with a type operand denotes the same positive constant as a literal. The value
  // is Clang's layout of T under the configured target; it is recorded as a trusted fact and
  // confirmed separately by the source correspondence. Only complete object types of constant
  // size are admitted: expression operands, VLAs, incomplete, function and void types, and
  // zero-sized (GNU empty) types are refused rather than approximated.
  std::optional<uint64_t> sizeofExtent(const UnaryExprOrTypeTraitExpr *e) {
    if (e->getKind() != UETT_SizeOf || !e->isArgumentType()) return std::nullopt;
    const QualType type = e->getArgumentType();
    if (type.isNull() || type->isDependentType() || type->isVariablyModifiedType() || type->isIncompleteType() ||
        type->isFunctionType() || type->isVoidType() || !type->isConstantSizeType())
      return std::nullopt;
    const uint64_t bytes = static_cast<uint64_t>(ctx.getTypeSizeInChars(type).getQuantity());
    if (bytes == 0 || bytes >= (uint64_t{1} << 31)) return std::nullopt;
    trust.insert("sizeof(" + type.getAsString(ctx.getPrintingPolicy()) + ")=" + std::to_string(bytes) +
                       ": Clang's layout of this complete type under the configured target");
    return bytes;
  }
  // Allocation result: `acquire(...)` or its implicit conversion to an object pointer.
  const CallExpr *acquisitionCall(const Expr *e) const {
    e = e->IgnoreParens();
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(e); cast && cast->getCastKind() == CK_BitCast)
      e = cast->getSubExpr()->IgnoreParens();
    const auto *c = dyn_cast<CallExpr>(e);
    return primitive(c,true) ? c : nullptr;
  }
  bool acquireInto(const VarDecl *v, const CallExpr *c, std::optional<unsigned> child = std::nullopt,
                   std::optional<OwnedFieldDestination> field = std::nullopt) {
    const auto *prim = primitive(c,true);
    const auto loc = c->getExprLoc();
    if (!child && (!v->getType()->isObjectPointerType() || v->getType().hasQualifiers() ||
        v->getType()->getPointeeType().hasQualifiers() || isa<ParmVarDecl>(v)))
      return fail(v->getLocation(),"allocation result requires an unqualified local object pointer");
    const auto *d = evalDescriptor(c->getArg(prim->descriptor),prim->record);
    if (!d || declaredInstances.empty()) return fail(loc,"unsupported allocator descriptor operand");
    const auto bytes = sizeLiteral(c->getArg(prim->size));
    const auto value = exportEntry ? valueOperand(c->getArg(prim->size)) : std::nullopt;
    if (!bytes && !value) return fail(loc,"allocation request requires a positive literal extent");
    if (!child && !slots.count(v)) {
      slots.emplace(v,static_cast<unsigned>(program.slots.size()));
      program.slots.push_back({v->getNameAsString(),Kind::Owner});
    }
    const auto instance = designation[d];
    if (const auto *record = child ? nullptr : v->getType()->getPointeeType()->getAsRecordDecl())
      if ((record = record->getDefinition()) && record->isStruct())
        instanceRecords[v].push_back({record,instance.value_or(declaredInstances.front()),prim->alignment,
                                      c->getDirectCallee()->getNameAsString()});
    emit(Op::AllocatorRequire,descriptorSlots.at(d),instance.value_or(declaredInstances.front()),loc);
    const unsigned key = value ? *value : literalSymbol(*bytes);
    if (exportEntry && !child && !value) {
      if (recordKey) return fail(loc,"one exported record per construction");
      recordKey = key;
    }
    const unsigned next = fresh();
    auto& block = program.blocks[current];
    block.guard = Guard::TryAllocSized;
    block.slot = child ? *child : slots.at(v);
    block.allocator = instance.value_or(declaredInstances.front());
    block.extent = key;
    block.allocationField = field;
    block.line = line(loc);
    block.successors = {next,next};
    current = next;
    return true;
  }
  bool releaseThrough(const CallExpr *c, const AllocatorPrimitive &prim) {
    const auto loc = c->getExprLoc();
    const auto *d = evalDescriptor(c->getArg(prim.descriptor),prim.record);
    if (!d) return fail(loc,"unsupported allocator descriptor operand");
    const auto bytes = sizeLiteral(c->getArg(prim.size));
    // P4: in a consumed-record provider, the size may be the record's premised extent member.
    std::optional<IntProjection> sizeMember;
    if (!bytes && consumedEntry && consumedRecordVar)
      if (const auto *m = dyn_cast<MemberExpr>(c->getArg(prim.size)->IgnoreParenImpCasts()))
        if (const auto *f = m->isArrow() && binding(m->getBase()) == consumedRecordVar ?
                dyn_cast<FieldDecl>(m->getMemberDecl()) : nullptr;
            f && !unmodeledMembers.count(f) && ctx.hasSameType(f->getType(),ctx.getSizeType()))
          // Any size_t member of the record; the engines admit it only while it is the
          // member related to this child (the premised extent member, E6).
          sizeMember = IntProjection{program.integerRecord->record,memberOrdinal(f),
                                     static_cast<unsigned>(ctx.getTypeSize(f->getType())),
                                     ctx.getFieldOffset(f),scalarSignatureType(ctx,f->getType())};
    if (!bytes && !sizeMember) return fail(loc,"release requires a positive literal size operand");
    // The released pointer is a tracked base, or a byte-pointer displacement of one.
    const Expr *pointer = c->getArg(prim.base)->IgnoreParens();
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(pointer); cast && cast->getCastKind() == CK_BitCast)
      pointer = cast->getSubExpr()->IgnoreParens();
    uint64_t offset = 0;
    if (const auto *add = dyn_cast<BinaryOperator>(pointer); add && add->getOpcode() == BO_Add) {
      const auto *cast = dyn_cast<CStyleCastExpr>(add->getLHS()->IgnoreParens());
      const auto *literal = dyn_cast<IntegerLiteral>(add->getRHS()->IgnoreParens());
      if (!cast || cast->getCastKind() != CK_BitCast || !literal || literal->getValue().getActiveBits() > 31 ||
          !(ctx.hasSameType(cast->getType(),ctx.getPointerType(ctx.CharTy)) ||
            ctx.hasSameType(cast->getType(),ctx.getPointerType(ctx.UnsignedCharTy))))
        return fail(loc,"unsupported released pointer displacement");
      offset = literal->getValue().getZExtValue();
      pointer = cast->getSubExpr()->IgnoreParens();
    }
    const auto *owner = binding(pointer);
    const auto child = ownedChild(pointer);
    if (!child && (!slots.count(owner) || program.slots[slots.at(owner)].kind != Kind::Owner))
      return fail(loc,"release requires a tracked allocation base");
    const unsigned released = child ? *child : slots.at(owner);
    if (sizeMember && !child) return fail(loc,"member-sized release of a non-owned pointer");
    const unsigned size = program.blocks[current].instructions.size();
    if (!sizeMember) {
      emit(Op::DefineInt,0,0,loc);
      program.blocks[current].instructions.back().literal = static_cast<std::int64_t>(*bytes);
    }
    const unsigned displacement = program.blocks[current].instructions.size();
    emit(Op::DefineInt,0,0,loc);
    program.blocks[current].instructions.back().literal = static_cast<std::int64_t>(offset);
    // DC1: a direct record admits no release (child release by member is outside DirectRecord.lean's subset, and
    // the lent record is never released).
    if (consumedEntry && consumedEntry->direct)
      return fail(loc,"release is outside the direct-record subset");
    emit(Op::ReleaseSized,released,descriptorSlots.at(d),loc);
    auto& op = program.blocks[current].instructions.back();
    if (sizeMember) op.projection = *sizeMember;
    else op.value = DefinitionSite{current,size};
    op.offset = DefinitionSite{current,displacement};
    return true;
  }
  // A local descriptor: copied from a descriptor value, or otherwise initialized.
  bool declareDescriptor(const VarDecl *v, const AllocatorPrimitive &prim) {
    const auto loc = v->getLocation();
    if (v->getType().hasQualifiers()) return fail(loc,"unsupported qualified allocator descriptor");
    const auto slot = static_cast<unsigned>(program.slots.size());
    program.slots.push_back({v->getNameAsString(),Kind::Allocator});
    const auto *source = descriptorValue(v->getInit(),prim.record);
    descriptorSlots.emplace(v,slot);
    if (source && prim.copyPreservesInstance) {
      emit(Op::AllocatorCopy,descriptorSlots.at(source),slot,loc);
      designation[v] = designation[source];
      return true;
    }
    if (!source && (v->getInit()->HasSideEffects(ctx) || mentionsOwner(v->getInit())))
      return fail(loc,"unsupported allocator descriptor initializer");
    emit(Op::AllocatorInvalidate,slot,0,loc);
    designation[v] = std::nullopt;
    return true;
  }
  // Assignment to descriptor storage: a whole-descriptor copy, or a member write.
  // Distinct descriptor formals may designate the same storage. A write through
  // one formal therefore removes the designation of every other formal.
  void invalidateAliases(const VarDecl *d, SourceLocation loc) {
    if (!isa<ParmVarDecl>(d)) return;
    for (const auto *other : descriptorFormals)
      if (other != d) {
        emit(Op::AllocatorInvalidate,descriptorSlots.at(other),0,loc);
        designation[other] = std::nullopt;
      }
  }
  bool assignDescriptor(const VarDecl *d, const BinaryOperator *b) {
    const auto loc = b->getExprLoc();
    const auto *lhs = b->getLHS()->IgnoreParens();
    const bool whole = !isa<MemberExpr>(lhs);
    const auto *record = isa<ParmVarDecl>(d) ? descriptorRecord(d->getType()->getPointeeType()) : descriptorRecord(d->getType());
    const auto *prim = interfaceFor(record);
    const auto *source = whole && prim ? descriptorValue(b->getRHS(),record) : nullptr;
    if (source && prim->copyPreservesInstance && source != d) {
      emit(Op::AllocatorCopy,descriptorSlots.at(source),descriptorSlots.at(d),loc);
      designation[d] = designation[source];
      invalidateAliases(d,loc);
      return true;
    }
    if (b->getRHS()->HasSideEffects(ctx) || mentionsOwner(b->getRHS()))
      return fail(loc,"unsupported allocator descriptor assignment operand");
    emit(Op::AllocatorInvalidate,descriptorSlots.at(d),0,loc);
    designation[d] = std::nullopt;
    invalidateAliases(d,loc);
    return true;
  }
  const FieldDecl *receiverField(const Expr *expr) const {
    const auto *member = dyn_cast<MemberExpr>(operand(expr));
    if (!storageReceiver || !member || !member->isArrow() || binding(member->getBase()) != storageReceiver)
      return nullptr;
    auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    return field && field->getParent() == storageRecord ? field : nullptr;
  }
  bool allocateField(const FieldDecl *field, const Expr *rhs) {
    auto *cast = dyn_cast<ImplicitCastExpr>(rhs);
    const auto *call = cast && cast->getCastKind() == CK_BitCast ? dyn_cast<CallExpr>(cast->getSubExpr()) : nullptr;
    if (!call || !libraryCall(call,Builtin::BImalloc) || !ctx.hasSameType(rhs->getType(),field->getType()))
      return fail(rhs->getExprLoc(),"expected a compatible allocation result for owned field");
    const auto *size = dyn_cast<UnaryExprOrTypeTraitExpr>(call->getArg(0));
    const auto *deref = size && !size->isArgumentType() ? dyn_cast<UnaryOperator>(size->getArgumentExpr()->IgnoreParens()) : nullptr;
    if (!size || size->getKind() != UETT_SizeOf || !deref || deref->getOpcode() != UO_Deref ||
        receiverField(deref->getSubExpr()) != field || !ctx.hasSameType(size->getTypeOfArgument(),ctx.IntTy))
      return fail(rhs->getExprLoc(),"unbound scalar allocation extent");
    const auto [it,inserted] = ownedFieldSlots.emplace(field,program.slots.size());
    if (inserted) {
      program.slots.push_back({field->getNameAsString(),Kind::Owner});
      program.aggregate->fields.push_back(it->second);
    }
    emitAllocation(it->second,ctx.getTypeSizeInChars(size->getTypeOfArgument()).getQuantity(),
                   call->getExprLoc(),OwnedFieldDestination{program.aggregate->root,0,field->getFieldIndex()});
    return true;
  }
  const FieldDecl *scalarChild(const Expr *expr) const {
    auto *deref = dyn_cast<UnaryOperator>(expr->IgnoreParens());
    if (!deref || deref->getOpcode() != UO_Deref || !ctx.hasSameType(deref->getType(),ctx.IntTy))
      return nullptr;
    auto *field = receiverField(deref->getSubExpr());
    return field && ownedFieldSlots.count(field) ? field : nullptr;
  }
  RootScalarPlace rootPlace(const FieldDecl *field) const {
    return {{program.aggregate->root,0,field->getFieldIndex()},ctx.getIntWidth(ctx.IntTy),
            static_cast<unsigned>(ctx.getTypeAlignInChars(ctx.IntTy).getQuantity())};
  }
  // Bind the typed layout of a record reached through an instance acquisition.
  // Without a declared alignment guarantee no premise is emitted, and both
  // engines then refuse every typed access to the allocation.
  bool bindInstanceRecord(const Expr *e) {
    const auto *member = e ? dyn_cast<MemberExpr>(e->IgnoreParenImpCasts()) : nullptr;
    if (!member || !member->isArrow()) return true;
    const auto entry = instanceRecords.find(binding(member->getBase()));
    const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    if (entry == instanceRecords.end() || !field) return true;
    const auto *record = field->getParent();
    if (integerRecord && integerRecord != record)
      return fail(member->getExprLoc(),"one configured record per invocation");
    if (!integerRecord) {
      const auto object = member->getBase()->getType()->getPointeeType().getUnqualifiedType();
      if (!bindIntegerLayout(record,object,ctx.getTypeSizeInChars(object).getQuantity())) return false;
    }
    for (const auto& acquisition : entry->second) {
      if (acquisition.record != record) return fail(member->getExprLoc(),"one configured record per invocation");
      if (!acquisition.alignment) continue;
      const auto [at,inserted] = program.allocatorAlignments.emplace(acquisition.instance,*acquisition.alignment);
      if (!inserted && at->second != *acquisition.alignment)
        return fail(member->getExprLoc(),"conflicting declared alignment guarantees");
      trust.insert("allocator contract " + acquisition.function + ": declared alignment guarantee of " +
                   std::to_string(*acquisition.alignment) + " bytes for every successful acquisition "
                   "(a declared premise, not proved of the implementation)");
    }
    return true;
  }
  const FieldDecl *integerMember(const MemberExpr *member) const {
    if (!member || !member->isArrow() || !slots.count(binding(member->getBase()))) return nullptr;
    auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    return field && field->getParent() == integerRecord && ctx.hasSameType(member->getType(),ctx.IntTy) ?
      field : nullptr;
  }
  // A member of the configured record with a supported integer type other than
  // int. It may be assigned from an int operand; the engines check that the
  // stored value is representable in the member type.
  const FieldDecl *wideIntegerMember(const MemberExpr *member) const {
    if (!member || !member->isArrow() || !slots.count(binding(member->getBase()))) return nullptr;
    auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    return field && field->getParent() == integerRecord && !dataPointerMember(field) &&
      !scalarSignatureType(ctx,member->getType()).empty() ? field : nullptr;
  }
  bool dataPointerMember(const FieldDecl *field) const {
    const auto type = field->getType();
    return type->isPointerType() && !type->getPointeeType()->isFunctionType() && !descriptorMember(field) &&
           !ownedMembers.count(field);
  }
  // ---- Owned record members (D3c) ----
  // A data-pointer member of the instance-acquired record that the function
  // assigns an acquisition result or a local object pointer. Its only
  // representation is a child owner slot of the local-storage shape; it never
  // has a pointer cell. The classification is a syntactic pre-scan of the body,
  // recomputed independently by source correspondence.
  std::set<const FieldDecl *> ownedMembers;
  std::map<const FieldDecl *,unsigned> ownedChildSlots;
  void classifyOwnedMembers(const Stmt *s) {
    if (!s) return;
    if (const auto *b = dyn_cast<BinaryOperator>(s); b && b->getOpcode() == BO_Assign)
      if (const auto *member = dyn_cast<MemberExpr>(b->getLHS()->IgnoreParens()); member && member->isArrow())
        if (const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
            field && field->getType()->isObjectPointerType() && !descriptorMember(field)) {
          const auto *rhs = operand(b->getRHS());
          const auto *local = dyn_cast<DeclRefExpr>(rhs) ? dyn_cast<VarDecl>(cast<DeclRefExpr>(rhs)->getDecl()) : nullptr;
          if (acquisitionCall(b->getRHS()) || (local && !isa<ParmVarDecl>(local) && local->isLocalVarDecl() &&
                                               local->getType()->isObjectPointerType()))
            ownedMembers.insert(field);
        }
    for (const auto *child : s->children()) classifyOwnedMembers(child);
  }
  // The child owner slot named by `r->f` for an owned member f of the record
  // acquired into r. The first use binds the record as the shape's root.
  std::optional<unsigned> ownedChild(const Expr *e) {
    const auto *member = e ? dyn_cast<MemberExpr>(operand(e)->IgnoreParenImpCasts()) : nullptr;
    const auto *field = member && member->isArrow() ? dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
    const auto *owner = member ? binding(member->getBase()) : nullptr;
    if (!field || !ownedMembers.count(field) || !owner || !slots.count(owner) || !instanceRecords.count(owner))
      return std::nullopt;
    if (!bindInstanceRecord(member) || !program.integerRecord) return std::nullopt;
    const unsigned root = slots.at(owner);
    if (!program.aggregate) {
      program.aggregate.emplace();
      program.aggregate->mode.reset();
      program.aggregate->root = root;
    } else if ((program.aggregate->mode && !consumedEntry) || program.aggregate->root != root) {
      fail(member->getExprLoc(),"owned members require one record owner");
      return std::nullopt;
    }
    const auto [it,inserted] = ownedChildSlots.emplace(field,program.slots.size());
    if (inserted) {
      program.slots.push_back({field->getNameAsString(),Kind::Owner});
      program.aggregate->fields.push_back(it->second);
      program.ownedFields[it->second] = {program.integerRecord->record,memberOrdinal(field)};
    }
    return it->second;
  }
  const FieldDecl *pointerMember(const MemberExpr *member) const {
    if (!member || !member->isArrow() || !slots.count(binding(member->getBase()))) return nullptr;
    auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    return field && field->getParent() == integerRecord && dataPointerMember(field) ? field : nullptr;
  }
  // The pointer representation an assignment stores: a null pointer constant, or
  // the address of a string literal or of an object with static storage duration.
  std::optional<bool> pointerConstant(const Expr *rhs) const {
    if (rhs->HasSideEffects(ctx)) return {};
    if (rhs->isNullPointerConstant(ctx,Expr::NPC_NeverValueDependent)) return false;
    const Expr *e = rhs->IgnoreParens();
    while (const auto *cast = dyn_cast<ImplicitCastExpr>(e)) {
      if (cast->getCastKind() != CK_NoOp && cast->getCastKind() != CK_BitCast &&
          cast->getCastKind() != CK_ArrayToPointerDecay) return {};
      if (cast->getCastKind() == CK_ArrayToPointerDecay) {
        const auto *array = cast->getSubExpr()->IgnoreParens();
        if (isa<StringLiteral>(array)) return true;
        if (const auto *ref = dyn_cast<DeclRefExpr>(array))
          if (const auto *var = dyn_cast<VarDecl>(ref->getDecl()); var && var->isFileVarDecl()) return true;
        return {};
      }
      e = cast->getSubExpr()->IgnoreParens();
    }
    if (const auto *address = dyn_cast<UnaryOperator>(e); address && address->getOpcode() == UO_AddrOf)
      if (const auto *ref = dyn_cast<DeclRefExpr>(address->getSubExpr()->IgnoreParens()))
        if (const auto *var = dyn_cast<VarDecl>(ref->getDecl()); var && var->isFileVarDecl())
          return true;
    return {};
  }
  // `member != NULL` (either operand order) on a data-pointer member.
  const MemberExpr *pointerTest(const BinaryOperator *binary) const {
    if (binary->getOpcode() != BO_NE) return nullptr;
    for (auto [load,other] : {std::pair{binary->getLHS(),binary->getRHS()},std::pair{binary->getRHS(),binary->getLHS()}}) {
      const auto *cast = dyn_cast<ImplicitCastExpr>(load->IgnoreParens());
      if (!cast || cast->getCastKind() != CK_LValueToRValue ||
          !other->isNullPointerConstant(ctx,Expr::NPC_NeverValueDependent) || other->HasSideEffects(ctx)) continue;
      const auto *member = dyn_cast<MemberExpr>(cast->getSubExpr()->IgnoreParens());
      if (pointerMember(member)) return member;
    }
    return nullptr;
  }
  std::optional<DefinitionSite> lowerCallSite(const CallExpr *call) {
    auto loc = call->getExprLoc();
    const auto *callee = call->getDirectCallee();
    const auto *ref = dyn_cast<DeclRefExpr>(operand(call->getCallee()));
    if (!inLocalProvider && externalDeclaration && callee == externalDeclaration) {
      if (!ref || ref->getDecl() != callee || call->getNumArgs() != 1 || callee->getNumParams() != 1)
        return {};
      const auto formal = callee->getParamDecl(0)->getOriginalType();
      if (!formal->isPointerType() || !formal->getPointeeType().isConstQualified()) return {};
      const auto *arg = call->getArg(0)->IgnoreParens();
      unsigned loan = program.slots.size();
      bool temporary = false;
      if (!arg->HasSideEffects(ctx) && arg->isNullPointerConstant(ctx,Expr::NPC_ValueDependentIsNotNull)) {
        program.slots.push_back({"null",Kind::Loan});
        emit(Op::SetNull,loan,0,loc);
      } else {
        if (!integerRecord || formal->getPointeeType()->getAsRecordDecl() != integerRecord) return {};
        if (auto *conversion = dyn_cast<ImplicitCastExpr>(arg); conversion && conversion->getCastKind() == CK_NoOp)
          arg = conversion->getSubExpr();
        const auto *actual = binding(arg);
        if (!actual || !slots.count(actual) || !actual->getType()->isPointerType() ||
            actual->getType()->getPointeeType()->getAsRecordDecl() != integerRecord) return {};
        auto slot = slots.at(actual);
        if (program.slots[slot].kind == Kind::Loan) loan = slot;
        else if (program.slots[slot].kind == Kind::Owner) {
          program.slots.push_back({"reader",Kind::Loan});
          emit(Op::Shared,slot,loan,loc);
          temporary = true;
        } else return {};
      }
      auto site = DefinitionSite{current,static_cast<unsigned>(program.blocks[current].instructions.size())};
      emit(Op::CallLocal,0,0,loc);
      program.blocks[current].instructions.back().arguments.emplace_back(loan);
      localCalls.push_back({site,callee});
      if (temporary) emit(Op::End,loan,0,loc);
      return site;
    }
    if (inLocalProvider || !ref || ref->getDecl() != callee || !callee ||
        callee->getPreviousDecl() || callee->getMostRecentDecl() != callee ||
        !callee->doesThisDeclarationHaveABody() || callee->getStorageClass() != SC_Static ||
        callee->hasAttrs() || callee->isInlineSpecified() || callee->isVariadic() ||
        !callee->getType()->getAs<FunctionProtoType>() || call->getNumArgs() != callee->getNumParams() ||
        !(ctx.hasSameType(callee->getReturnType(),ctx.IntTy) || callee->getReturnType()->isVoidType()) ||
        !ctx.getSourceManager().isWrittenInMainFile(callee->getLocation())) return {};
    const auto *receiver = bound && bound->count(callee) ? bound->at(callee).exclusiveReceiver : nullptr;
    if (receiver) {
      if (const auto* field = bound->at(callee).consumedMember) {
        const auto* arg = call->getArg(receiver->getFunctionScopeIndex());
        if (!storageReceiver || binding(arg) != storageReceiver || arg->HasSideEffects(ctx) ||
            !ctx.hasSameType(arg->getType(),receiver->getOriginalType()) ||
            field->getParent() != storageRecord || !ownedFieldSlots.count(field)) return {};
        const unsigned loan = program.slots.size();
        program.slots.push_back({"writer",Kind::Loan});
        emit(Op::Exclusive,program.aggregate->root,loan,loc);
        auto site = DefinitionSite{current,static_cast<unsigned>(program.blocks[current].instructions.size())};
        emit(Op::CallLocal,0,0,loc);
        program.blocks[current].instructions.back().arguments.emplace_back(loan);
        localCalls.push_back({site,callee});
        emit(Op::End,loan,0,loc);
        return site;
      }
      const unsigned pos = receiver->getFunctionScopeIndex();
      const auto *base = binding(call->getArg(pos));
      const Expr *value = call->getArg(1-pos);
      if (!base || !slots.count(base) || program.slots[slots.at(base)].kind != Kind::Owner ||
          !ctx.hasSameType(base->getType(),receiver->getOriginalType()) ||
          receiver->getType()->getPointeeType()->getAsRecordDecl() != integerRecord ||
          call->getArg(pos)->HasSideEffects(ctx) || value->HasSideEffects(ctx)) return {};
      auto scalar = scalarValue(value);
      if (!scalar) return {};
      unsigned loan = program.slots.size();
      program.slots.push_back({"writer",Kind::Loan});
      emit(Op::Exclusive,slots.at(base),loan,loc);
      auto site = DefinitionSite{current,static_cast<unsigned>(program.blocks[current].instructions.size())};
      emit(Op::CallLocal,0,0,loc);
      auto &args = program.blocks[current].instructions.back().arguments;
      args = pos == 0 ? std::vector<CallArgument>{loan,*scalar} : std::vector<CallArgument>{*scalar,loan};
      localCalls.push_back({site,callee});
      emit(Op::End,loan,0,loc);
      return site;
    }
    if (callee->getNumParams() > 1) return {};
    std::optional<DefinitionSite> actual;
    if (callee->getNumParams()) {
      const auto *param = callee->getParamDecl(0);
      if (!plainParameter(param) || param->hasAttrs() ||
          !ctx.hasSameType(param->getOriginalType(),ctx.IntTy)) return {};
      actual = scalarValue(call->getArg(0));
      if (!actual) return {};
    }
    auto site = DefinitionSite{current,static_cast<unsigned>(program.blocks[current].instructions.size())};
    emit(Op::CallLocal,0,0,loc);
    if (actual) program.blocks[current].instructions.back().arguments.emplace_back(*actual);
    localCalls.push_back({site,callee});
    return site;
  }
  std::optional<DefinitionSite> scalarValue(const Expr *expr) {
    if (!ctx.hasSameType(expr->getType(),ctx.IntTy)) return {};
    expr = expr->IgnoreParens();
    const auto loc = expr->getExprLoc();
    auto definition = [&]() { return DefinitionSite{current,static_cast<unsigned>(program.blocks[current].instructions.size())}; };
    if (const auto *binary = dyn_cast<BinaryOperator>(expr); binary && binary->getOpcode() == BO_NE)
      if (!bindInstanceRecord(binary->getLHS()) || !bindInstanceRecord(binary->getRHS())) return {};
    if (const auto *binary = dyn_cast<BinaryOperator>(expr); binary && integerRecord)
      if (const auto *member = pointerTest(binary)) {
        unsigned loan = program.slots.size();
        program.slots.push_back({"reader",Kind::Loan});
        emit(Op::Shared,slots.at(binding(member->getBase())),loan,loc);
        auto site = definition();
        emit(Op::TestPointer,loan,0,loc);
        program.blocks[current].instructions.back().projection = pointerProjection(pointerMember(member));
        emit(Op::End,loan,0,loc);
        return site;
      }
    if (const auto *binary = dyn_cast<BinaryOperator>(expr); binary && binary->getOpcode() == BO_NE) {
      // Only impose a lowering order when both operands are pure or the other
      // operand is a literal. Side effects can change an ordinary lvalue read.
      const Expr *lhs = binary->getLHS(), *rhs = binary->getRHS();
      if ((lhs->HasSideEffects(ctx) && !isa<IntegerLiteral>(rhs->IgnoreParens())) ||
          (rhs->HasSideEffects(ctx) && !isa<IntegerLiteral>(lhs->IgnoreParens()))) return {};
      auto left = scalarValue(lhs);
      if (!left) return {};
      auto right = scalarValue(rhs);
      if (!right) return {};
      auto site = definition();
      emit(Op::NotEqualInt,0,0,loc);
      program.blocks[current].instructions.back().operands = std::array{*left,*right};
      return site;
    }
    if (auto *call = dyn_cast<CallExpr>(expr)) return lowerCallSite(call);
    if (const auto *lit = dyn_cast<IntegerLiteral>(expr)) {
      auto site = definition();
      emit(Op::DefineInt,0,0,loc);
      program.blocks[current].instructions.back().literal = lit->getValue().getSExtValue();
      return site;
    }
    const auto *load = dyn_cast<ImplicitCastExpr>(expr);
    if (!load || load->getCastKind() != CK_LValueToRValue) return {};
    if (auto local = scalarLocals.find(binding(expr)); local != scalarLocals.end()) return local->second;
    if (const auto *field = scalarChild(load->getSubExpr())) {
      auto site = definition();
      emit(Op::LoadRoot,ownedFieldSlots.at(field),0,loc);
      program.blocks[current].instructions.back().rootScalar = rootPlace(field);
      return site;
    }
    const auto *member = dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens());
    if (!bindInstanceRecord(member)) return {};
    const auto *field = integerMember(member);
    if (!field) return {};
    unsigned loan = program.slots.size();
    program.slots.push_back({"reader",Kind::Loan});
    emit(Op::Shared,slots.at(binding(member->getBase())),loan,loc);
    auto site = definition();
    emit(Op::LoadMember,loan,0,loc);
    program.blocks[current].instructions.back().projection = project(field);
    emit(Op::End,loan,0,loc);
    return site;
  }
  // Branch to a normalized true result immediately. Lower the right operand
  // only in the false continuation, including for left-associated OR chains.
  bool returnDisjunction(const Expr *expr) {
    std::vector<const Expr *> terms;
    while (const auto *binary = dyn_cast<BinaryOperator>(expr->IgnoreParens())) {
      if (binary->getOpcode() != BO_LOr) break;
      terms.push_back(binary->getRHS());
      expr = binary->getLHS();
    }
    terms.push_back(expr);
    std::reverse(terms.begin(),terms.end());
    for (auto *term : terms) {
      auto definition = scalarValue(term);
      if (!definition) return fail(term->getExprLoc(),"unsupported short-circuit operand");
      const auto pc = current;
      const auto yes = fresh(), no = fresh();
      program.blocks[pc].valueCondition = *definition;
      program.blocks[pc].successors = {yes,no};
      program.blocks[yes].scalarReturn = std::int64_t{1};
      current = no;
    }
    program.blocks[current].scalarReturn = std::int64_t{0};
    current = fresh();
    return true;
  }
  // Factory route: a conjunction, the allocator-validity query, and target-width
  // unsigned comparisons over scalar locals and constants.
  std::optional<bool> exportBranch(const Expr *predicate, unsigned yes, unsigned no) {
    const Expr *e = predicate->IgnoreParens();
    if (const auto *both = dyn_cast<BinaryOperator>(e); both && both->getOpcode() == BO_LAnd) {
      if (pendingMids.empty()) return fail(both->getExprLoc(),"unsupported conjunction position");
      const unsigned mid = pendingMids.front();
      pendingMids.erase(pendingMids.begin());
      if (!branchOn(both->getLHS(),mid,no)) return false;
      current = mid;
      return branchOn(both->getRHS(),yes,no);
    }
    bool negated = false;
    if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot) {
      e = u->getSubExpr()->IgnoreParens();
      negated = true;
    }
    auto& branch = program.blocks[current];
    if (const auto *c = dyn_cast<CallExpr>(e)) {
      const auto *callee = c->getDirectCallee();
      const auto q = callee ? bound->find(callee->getCanonicalDecl()) : bound->end();
      if (q == bound->end() || !q->second.descriptorQuery) return std::nullopt;
      const Expr *arg = c->getArg(0)->IgnoreParens();
      if (const auto *noop = dyn_cast<ImplicitCastExpr>(arg); noop && noop->getCastKind() == CK_NoOp)
        arg = noop->getSubExpr();
      const auto *d = dyn_cast_or_null<ParmVarDecl>(binding(arg));
      if (c->getNumArgs() != 1 || !d || !descriptorSlots.count(d))
        return fail(c->getExprLoc(),"descriptor query of a non-descriptor operand");
      branch.guard = Guard::Query;
      branch.slot = descriptorSlots.at(d);
      branch.line = line(c->getExprLoc());
      branch.successors = negated ? std::vector<unsigned>{no,yes} : std::vector<unsigned>{yes,no};
      trust.insert(callee->getNameAsString() + "=crust.query: a pure int query of the descriptor formal (checked against "
                   "its inline definition); its result is not interpreted: both outcomes are explored, and neither "
                   "establishes designation, validity or behavioural compliance of the allocator");
      return true;
    }
    if (const auto *cmp = dyn_cast<BinaryOperator>(e); cmp && cmp->isComparisonOp()) {
      auto operandOf = [&](const Expr *x) -> std::optional<CompareOperand> {
        if (const auto v = valueOperand(x)) return CompareOperand{true,*v};
        if (const auto c = sizeConstant(x)) return CompareOperand{false,*c};
        return std::nullopt;
      };
      const auto l = operandOf(cmp->getLHS()), r = operandOf(cmp->getRHS());
      if (!l || !r) return std::nullopt;
      const auto op = cmp->getOpcode();
      const char *name = op == BO_GT ? "gt" : op == BO_GE ? "ge" : op == BO_LT ? "lt" : op == BO_LE ? "le" :
                         op == BO_EQ ? "eq" : "ne";
      branch.guard = Guard::Compare;
      branch.compare = CompareBranch{name,*l,*r};
      branch.line = line(cmp->getExprLoc());
      branch.successors = negated ? std::vector<unsigned>{no,yes} : std::vector<unsigned>{yes,no};
      return true;
    }
    return std::nullopt;
  }
  // L3c: `E->f(E, a…) OP K` (or its negation), K an int literal: a dispatch whose outcomes are routed by their
  // returned value. Any other use of an indirect call's result is refused.
  std::optional<bool> dispatchBranch(const Expr *predicate, unsigned yes, unsigned no) {
    const Expr *e = predicate->IgnoreParens();
    bool negated = false;
    if (const auto *u = dyn_cast<UnaryOperator>(e); u && u->getOpcode() == UO_LNot) {
      e = u->getSubExpr()->IgnoreParens();
      negated = true;
    }
    if (const auto *cmp = dyn_cast<BinaryOperator>(e); cmp && cmp->isComparisonOp())
      if (const auto *call = dyn_cast<CallExpr>(cmp->getLHS()->IgnoreParenImpCasts());
          call && consumedEntry && ((!call->getDirectCallee() && !consumedEntry->interfaceSlots.empty()) ||
                                    directCallee(call))) {
        const Expr *rhs = cmp->getRHS()->IgnoreParenImpCasts();
        bool minus = false;
        if (const auto *u = dyn_cast<UnaryOperator>(rhs); u && u->getOpcode() == UO_Minus) {
          minus = true;
          rhs = u->getSubExpr()->IgnoreParenImpCasts();
        }
        const auto *k = dyn_cast<IntegerLiteral>(rhs);
        if (!k || !ctx.hasSameType(call->getType(), ctx.IntTy))
          return fail(cmp->getExprLoc(), "unsupported dispatch result use: an int result compared with an int literal");
        auto d = directCallee(call) ? directDispatch(call) : receiverDispatch(call);
        if (!d) return false;
        const auto op = cmp->getOpcode();
        const char *name = op == BO_LT ? "lt" : op == BO_LE ? "le" : op == BO_GT ? "gt" : op == BO_GE ? "ge" :
                           op == BO_EQ ? "eq" : "ne";
        const auto value = static_cast<std::int64_t>(k->getValue().getSExtValue());
        d->test = std::make_pair(std::string(name), minus ? -value : value);
        auto &block = program.blocks[current];
        block.guard = Guard::Dispatch;
        block.slot = d->recv;
        block.line = line(cmp->getExprLoc());
        block.dispatch = std::move(*d);
        block.successors = negated ? std::vector<unsigned>{no,yes} : std::vector<unsigned>{yes,no};
        return true;
      }
    return std::nullopt;
  }
  bool branchOn(const Expr *predicate, unsigned yes, unsigned no) {
    if (unmodelledCondition(predicate)) {  // S2: either successor (the model's nondeterministic `edges`)
      program.blocks[current].successors = {yes, no};
      return true;
    }
    if (const auto handled = dispatchBranch(predicate,yes,no)) return *handled;
    if (exportEntry)
      if (const auto handled = exportBranch(predicate,yes,no)) return *handled;
    if (providerArithmetic())
      if (const auto handled = providerBranch(predicate,yes,no)) return *handled;
    auto &branch = program.blocks[current];
    branch.successors = {yes,no};
    const Expr *test = operand(predicate);
    bool negated = false;
    if (auto *neg = dyn_cast<UnaryOperator>(test); neg && neg->getOpcode()==UO_LNot) {
      test = neg->getSubExpr();
      negated = true;
    }
    const VarDecl *owner = binding(test);
    const Expr *raw = predicate->IgnoreParens();
    bool rawNegated = false;
    if (const auto *u = dyn_cast<UnaryOperator>(raw); u && u->getOpcode() == UO_LNot) {
      raw = u->getSubExpr()->IgnoreParens();
      rawNegated = true;
    }
    if (consumedEntry && !consumedEntry->path.empty() && receiverExpr(raw)) {
      // L3d: the actual null test of the access path's value selects the root's alternative.
      branch.guard = Guard::Present;
      branch.slot = consumedRoot;
      branch.line = line(predicate->getExprLoc());
      if (rawNegated) branch.successors = {no,yes};
    } else
    if (slots.count(owner) && (program.slots[slots.at(owner)].kind == Kind::Owner ||
        (inspection && owner == inspection->source))) {
      branch.guard = Guard::Present;
      branch.slot = slots.at(owner);
      branch.line = line(predicate->getExprLoc());
      if (negated) branch.successors = {no,yes};
    } else if (const auto child = closedScalar() ? ownedChild(test) : std::nullopt) {
      branch.guard = Guard::Present;
      branch.slot = *child;
      branch.line = line(predicate->getExprLoc());
      if (negated) branch.successors = {no,yes};
    } else if (const auto *field = receiverField(test); field && ownedFieldSlots.count(field)) {
      branch.guard = Guard::Present;
      branch.slot = ownedFieldSlots.at(field);
      branch.line = line(predicate->getExprLoc());
      if (negated) branch.successors = {no,yes};
    } else if (closedScalar() && !inLocalProvider) {
      const auto id = scalarValue(predicate);
      if (!id) return fail(predicate->getExprLoc(),"unsupported scalar condition operands");
      program.blocks[current].valueCondition = *id;
    } else if (!condition(predicate)) {
      return fail(predicate->getExprLoc(),"unsupported conditional expression");
    }
    return true;
  }
  // A homogeneous, left-associated chain. Field values are read only in
  // the source view. Both possible outcomes must pass the resource checker.
  bool fieldPredicate(const Expr *value, SourceLocation loc) {
    const auto *top = dyn_cast<BinaryOperator>(value);
    if (!top || !top->isLogicalOp() || ctx.getCharWidth() != 8 || ctx.getTypeSize(ctx.IntTy) != 32)
      return fail(loc,"unsupported field predicate");
    const bool all = top->getOpcode() == BO_LAnd;
    std::vector<const Expr *> atoms;
    for (;;) {
      const auto *b = dyn_cast<BinaryOperator>(value);
      if (!b || b->getOpcode() != top->getOpcode()) break;
      atoms.push_back(b->getRHS());
      if (atoms.size() >= 4) return fail(loc,"too many predicate operands");
      value = b->getLHS();
    }
    atoms.push_back(value);
    std::reverse(atoms.begin(),atoms.end());
    std::string plan = all ? "all" : "any";
    std::vector<unsigned> blocks{current};
    while (blocks.size() < atoms.size()) blocks.push_back(fresh());
    const unsigned yes = fresh(), no = fresh();
    program.blocks[yes].scalarReturn = 1;
    program.blocks[no].scalarReturn = 0;
    for (size_t j = 0; j < atoms.size(); ++j) {
      auto &br = program.blocks[blocks[j]];
      const unsigned next = j+1 < atoms.size() ? blocks[j+1] : (all ? yes : no);
      unsigned positive = all ? next : yes, negative = all ? no : next;
      const Expr *x = atoms[j];
      if (!j && all && receiverExpr(x)) {
        plan += ",live";
        br.guard = Guard::Present;
        br.slot = consumedRoot;
        br.line = line(x->getExprLoc());
        br.successors = {positive,negative};
        continue;
      }
      const EnumConstantDecl *tag = nullptr;
      bool invert = false;
      const auto *cmp = dyn_cast<BinaryOperator>(x);
      const auto *zero = cmp && cmp->isEqualityOp() ? dyn_cast<IntegerLiteral>(cmp->getRHS()) : nullptr;
      if (zero) {
        if (!zero->getValue().isZero() || !ctx.hasSameType(zero->getType(),ctx.IntTy))
          return fail(loc,"expected int zero comparison");
        invert = cmp->getOpcode() == BO_EQ;
        x = cmp->getLHS();
      } else if (cmp && cmp->isEqualityOp()) {
        auto cast = [](const Expr *a) -> const Expr * {
          const auto *c = dyn_cast<ImplicitCastExpr>(a);
          return c && c->getCastKind() == CK_IntegralCast ? c->getSubExpr() : nullptr;
        };
        const auto *id = dyn_cast_or_null<DeclRefExpr>(cast(cmp->getRHS()));
        tag = id ? dyn_cast<EnumConstantDecl>(id->getDecl()) : nullptr;
        if (!tag || !ctx.hasSameType(id->getType(),ctx.IntTy) ||
            !ctx.hasSameType(cmp->getLHS()->getType(),ctx.UnsignedIntTy) ||
            !ctx.hasSameType(cmp->getRHS()->getType(),ctx.UnsignedIntTy) || !(x = cast(cmp->getLHS())))
          return fail(loc,"unsupported tag comparison");
        invert = cmp->getOpcode() == BO_NE;
      } else if (const auto *u = dyn_cast<UnaryOperator>(x); u && u->getOpcode() == UO_LNot) {
        invert = true;
        x = u->getSubExpr();
      }
      const auto *c = dyn_cast<ImplicitCastExpr>(x);
      const auto *m = c && c->getCastKind() == CK_LValueToRValue ? dyn_cast<MemberExpr>(c->getSubExpr()) : nullptr;
      const auto *f = m ? dyn_cast<FieldDecl>(m->getMemberDecl()) : nullptr;
      if (!f || !m->isArrow() || !receiverExpr(m->getBase()) || f->getParent() != consumedEntry->container ||
          f->isBitField() || f->getType().hasQualifiers() || ctx.getTypeSize(f->getType()) != 32 ||
          ctx.getFieldOffset(f)%32 || !ctx.hasSameType(f->getType(),x->getType()))
        return fail(loc,"unsupported predicate member");
      const auto field = f->getNameAsString() + "@" + std::to_string(ctx.getFieldOffset(f)/8);
      if (tag) {
        const auto *et = f->getType()->getAs<EnumType>();
        const auto *ed = et ? et->getDecl()->getDefinition() : nullptr;
        if (!ed || tag->getDeclContext() != ed || !ctx.hasSameType(ed->getIntegerType(),ctx.UnsignedIntTy) ||
            tag->getInitVal().getActiveBits() > 31 || tag->getInitVal().isNegative())
          return fail(loc,"unsupported enum representation");
        for (auto *k : ed->enumerators())
          if (k->getInitExpr()) return fail(loc,"expected consecutive implicit enumerators");
        plan += std::string(invert ? ",ne:" : ",eq:") + field + ":" + tag->getNameAsString() +
                "=" + std::to_string(tag->getInitVal().getZExtValue());
      } else {
        if (!ctx.hasSameType(x->getType(),ctx.IntTy)) return fail(loc,"expected signed int flag");
        plan += std::string(zero ? (invert ? ",eq0:" : ",ne0:") : (invert ? ",zero:" : ",nz:")) + field;
      }
      if (invert) std::swap(positive,negative);
      br.successors = {positive,negative};
    }
    if (plan != consumedEntry->predicate) return fail(loc,"field predicate differs from contract");
    current = fresh();
    return true;
  }

  bool scalarExit(const Expr *value, SourceLocation loc) {
    value = value->IgnoreParens();
    if (consumedEntry) {
      if (!consumedEntry->predicate.empty()) return fieldPredicate(value,loc);
      // A record provider's int result (M2a): an integer literal, possibly negated.
      bool negative = false;
      const Expr *operand = value;
      if (const auto *unary = dyn_cast<UnaryOperator>(operand); unary && unary->getOpcode() == UO_Minus) {
        negative = true;
        operand = unary->getSubExpr()->IgnoreParens();
      }
      const auto *literal = dyn_cast<IntegerLiteral>(operand);
      if (!consumedEntry->scalar || !literal || !ctx.hasSameType(value->getType(), ctx.IntTy) ||
          literal->getValue().getActiveBits() > 31)
        return fail(loc, "record provider returns only integer literals");
      const auto magnitude = static_cast<std::int64_t>(literal->getValue().getZExtValue());
      program.blocks[current].scalarReturn = negative ? -magnitude : magnitude;
      current = fresh();
      return true;
    }
    if (const auto *select = dyn_cast<ConditionalOperator>(value)) {
      const auto yes = fresh(), no = fresh();
      if (!branchOn(select->getCond(),yes,no)) return false;
      current = yes;
      if (!scalarExit(select->getTrueExpr(),loc)) return false;
      current = no;
      return scalarExit(select->getFalseExpr(),loc);
    }
    if (closedScalar()) {
        if (const auto *binary = dyn_cast<BinaryOperator>(value->IgnoreParens());
            binary && binary->getOpcode() == BO_LOr)
          return returnDisjunction(binary);
        auto result = scalarValue(value);
        if (!result) return fail(loc,"unsupported scalar return");
        program.blocks[current].scalarReturn = *result;
    } else {
        if (!ctx.hasSameType(value->getType(), inspection->field->getType()))
          return fail(loc, "unsupported inspection result conversion");
        if (const auto *cast = dyn_cast<ImplicitCastExpr>(value); cast && cast->getCastKind() == CK_IntegralCast) {
          const auto *literal = dyn_cast<IntegerLiteral>(cast->getSubExpr()->IgnoreParens());
          if (!literal || !literal->getValue().isZero()) return fail(loc,"unsupported scalar conversion");
          value = literal;
        }
        if (const auto *literal = dyn_cast<IntegerLiteral>(value)) {
          if (literal->getValue().getActiveBits() > 63) return fail(loc,"literal exceeds wire range");
          program.blocks[current].scalarReturn = static_cast<std::int64_t>(literal->getValue().getZExtValue());
        } else {
          const auto *load = dyn_cast<ImplicitCastExpr>(value);
          const auto *member = load && load->getCastKind() == CK_LValueToRValue ?
              dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *field = member ? dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
          if (!field || !member->isArrow() || binding(member->getBase()) != inspection->source ||
              field->getParent() != inspection->field->getParent() || field->isBitField() ||
              field->hasAttrs() || !ctx.hasSameType(field->getType(), inspection->field->getType()) ||
              member->getType().isVolatileQualified())
            return fail(loc, "unsupported scalar result place or load");
          auto& block = program.blocks[current];
          auto definition = static_cast<unsigned>(block.instructions.size());
          emit(Op::ReadField, slots.at(inspection->source), 0, load->getExprLoc());
          block.instructions.back().projection = project(field);
          block.scalarReturn = DefinitionSite{current,definition};
        }
    }
    current = fresh();
    return true;
  }
  IntProjection pointerProjection(const FieldDecl *field) const {
    return {program.integerRecord ? program.integerRecord->record : 0, memberOrdinal(field), 0,
            ctx.getFieldOffset(field), "ptr"};
  }
  IntProjection project(const FieldDecl *field) const {
    // This profile introduces exactly one record, designated by the formal.
    return {program.integerRecord ? program.integerRecord->record : 0, memberOrdinal(field), ctx.getIntWidth(field->getType()), ctx.getFieldOffset(field), scalarSignatureType(ctx,field->getType())};
  }
  // `return NULL;` with nothing live, or `return &r->first;` exporting the constructed record.
  bool exportReturn(const ReturnStmt *r) {
    const auto loc = r->getBeginLoc();
    const auto *value = r->getRetValue();
    if (!value) return fail(loc,"missing pointer result");
    if (value->isNullPointerConstant(ctx,Expr::NPC_NeverValueDependent)) {
      emit(Op::ExportNull,0,0,loc);
      current = fresh();
      return true;
    }
    const auto *address = dyn_cast<UnaryOperator>(value->IgnoreParens());
    const auto *member = address && address->getOpcode() == UO_AddrOf ?
        dyn_cast<MemberExpr>(address->getSubExpr()->IgnoreParens()) : nullptr;
    const auto *owner = member && member->isArrow() ? binding(member->getBase()) : nullptr;
    if (!member || member->getMemberDecl() != exportEntry->firstMember || !owner || !slots.count(owner) ||
        !program.aggregate || slots.at(owner) != program.aggregate->root ||
        !ctx.hasSameType(value->getType(),r->getRetValue()->getType()))
      return fail(loc,"export does not name the constructed record's first member");
    emit(Op::ExportRecord,slots.at(owner),0,loc);
    current = fresh();
    return true;
  }
  bool finishExport() {
    if (!program.aggregate || !program.integerRecord || !recordKey)
      return fail(SourceLocation(),"the exported record was never constructed");
    const auto child = ownedChildSlots.find(exportEntry->owned);
    if (child == ownedChildSlots.end() || program.aggregate->fields != std::vector<unsigned>{child->second})
      return fail(SourceLocation(),"the exported record's owned child was never installed");
    auto& g = *program.aggregate;
    g.mode = PackageMode::Construct;
    g.allocator = declaredInstances.front();
    ExitRecord e{g.root,declaredInstances.front(),*recordKey,exportEntry->alignment};
    e.descriptor = std::make_pair(memberOrdinal(exportEntry->descriptor),declaredInstances.front());
    e.child = std::make_pair(child->second,memberOrdinal(exportEntry->extent));
    program.ownedExtents[child->second] = {program.integerRecord->record,memberOrdinal(exportEntry->extent)};
    program.exitRecord = e;
    return true;
  }
  // S1-C: the body under the entry condition. Its first statement declares the condition value, initialized by the
  // condition accessor applied to formal 0; the next is an `if` testing exactly that value (`!v` or `v`). Under the
  // condition the test's outcome is decided: the result is the declaration (only for a non-null condition, where it
  // names the path's level-1 value), the selected branch, and the statements after the `if` unless the selected
  // branch ends in a return. A null condition value has no other use. The excluded branch is never lowered.
  const Stmt *specializedBody(const FunctionDecl *fn) {
    const auto &c = *consumedEntry->condition;
    auto *b = dyn_cast_or_null<CompoundStmt>(fn->getBody());
    const auto loc = fn->getLocation();
    auto *decl = b && b->size() >= 2 ? dyn_cast<DeclStmt>(b->body_front()) : nullptr;
    const auto *v = decl && decl->isSingleDecl() ? dyn_cast<VarDecl>(decl->getSingleDecl()) : nullptr;
    const auto *call = v && v->hasInit() && v->getStorageClass() == SC_None && !v->hasAttrs() && !v->getType().hasQualifiers()
                           ? dyn_cast<CallExpr>(v->getInit()->IgnoreParens()) : nullptr;
    const Expr *arg = call && call->getNumArgs() == 1 && call->getDirectCallee() &&
                              call->getDirectCallee()->getCanonicalDecl() == c.accessor->getCanonicalDecl()
                          ? call->getArg(0)->IgnoreParens() : nullptr;
    if (const auto *noop = dyn_cast_or_null<ImplicitCastExpr>(arg); noop && noop->getCastKind() == CK_NoOp)
      arg = noop->getSubExpr()->IgnoreParens();
    const auto *load = dyn_cast_or_null<ImplicitCastExpr>(arg);
    const auto *ref = load && load->getCastKind() == CK_LValueToRValue ? dyn_cast<DeclRefExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
    if (!ref || fn->getNumParams() == 0 || ref->getDecl() != fn->getParamDecl(0) ||
        !ctx.hasSameType(v->getType(), ctx.getPointerType(c.target))) {
      fail(loc, "the condition value is not the condition accessor's read of formal 0, declared first");
      return nullptr;
    }
    auto *ifs = dyn_cast<IfStmt>(*std::next(b->body_begin()));
    const Expr *test = ifs && !ifs->getInit() && !ifs->getConditionVariable() && !ifs->isConsteval()
                           ? ifs->getCond()->IgnoreParens() : nullptr;
    bool negated = false;
    if (const auto *u = dyn_cast_or_null<UnaryOperator>(test); u && u->getOpcode() == UO_LNot) {
      negated = true;
      test = u->getSubExpr()->IgnoreParens();
    }
    if (const auto *pb = dyn_cast_or_null<ImplicitCastExpr>(test); pb && pb->getCastKind() == CK_PointerToBoolean)
      test = pb->getSubExpr()->IgnoreParens();
    const auto *tl = dyn_cast_or_null<ImplicitCastExpr>(test);
    const auto *tr = tl && tl->getCastKind() == CK_LValueToRValue ? dyn_cast<DeclRefExpr>(tl->getSubExpr()->IgnoreParens()) : nullptr;
    if (!tr || tr->getDecl() != v) {
      fail(loc, "the condition value is not tested by the next statement");
      return nullptr;
    }
    Stmt *branch = negated == c.null ? ifs->getThen() : ifs->getElse();
    const auto *compound = dyn_cast_or_null<CompoundStmt>(branch);
    const bool ends = branch && (isa<ReturnStmt>(branch) || (compound && !compound->body_empty() &&
                                                             isa<ReturnStmt>(compound->body_back())));
    std::vector<Stmt *> view;
    if (!c.null) view.push_back(decl);
    if (branch) view.push_back(branch);
    if (!ends) view.insert(view.end(), std::next(b->body_begin(), 2), b->body_end());
    std::function<bool(const Stmt *)> mentions = [&](const Stmt *n) {
      if (!n) return false;
      if (const auto *r = dyn_cast<DeclRefExpr>(n); r && r->getDecl() == v) return true;
      for (const auto *k : n->children()) if (mentions(k)) return true;
      return false;
    };
    if (c.null && std::any_of(view.begin(), view.end(), mentions)) {
      fail(loc, "the condition value is used other than by its test");
      return nullptr;
    }
    return CompoundStmt::Create(ctx, view, FPOptionsOverride(), b->getLBracLoc(), b->getRBracLoc());
  }
  bool body(const FunctionDecl *fn) {
    if (closedScalar() && !inLocalProvider && !bindDescriptors(fn)) return false;
    if (closedScalar() && !inLocalProvider && !descriptorFormals.empty()) classifyOwnedMembers(fn->getBody());
    const Stmt *analysed = fn->getBody();
    if (consumedEntry && consumedEntry->condition && !(analysed = specializedBody(fn))) return false;  // S1-C
    if (!stmt(analysed, true)) return false;
    if (exportEntry && !finishExport()) return false;
    for (auto &block : program.blocks) {
      if (!block.successors.empty() || block.guard != Guard::None || block.unreachable) continue;
      for (auto [base,loan] : sharedFrames) {
        block.instructions.push_back({Op::End,loan});
        block.instructions.push_back({Op::Destroy,base});
      }
    }
    return true;
  }
  void bindScalarParameters(const FunctionDecl *provider,std::vector<FormalArgument>& formals) {
    scalarLocals.clear();
    const auto *receiver = bound && bound->count(provider) ?
        bound->at(provider).exclusiveReceiver : nullptr;
    for (auto *arg : provider->parameters()) {
      if (arg == receiver) {
        unsigned loan = program.slots.size();
        program.slots.push_back({"receiver",Kind::Loan});
        slots.emplace(arg,loan);
        formals.push_back({FormalUse::Exclusive,loan});
      } else {
        formals.push_back({FormalUse::Int});
        const unsigned ordinal = program.blocks[current].instructions.size();
        emit(Op::ArgumentInt,arg->getFunctionScopeIndex(),0,arg->getLocation());
        scalarLocals.emplace(arg,DefinitionSite{current,ordinal});
      }
    }
  }
  bool receiverBody(const FunctionDecl *fn, const ParmVarDecl *receiver) {
    auto object = receiver->getType()->getPointeeType();
    auto *record = object->getAsRecordDecl();
    if (!record || !(record = record->getDefinition()) || object.hasQualifiers())
      return fail(receiver->getLocation(),"expected complete receiver record");
    const auto *projected = bound->at(fn->getCanonicalDecl()).consumedMember;
    if (!projected && !bindIntegerLayout(record,object,ctx.getTypeSizeInChars(object).getQuantity())) return false;
    consumedMember = projected;
    projectedReceiver = receiver;
    inLocalProvider = true;
    program.localEntries[current].returnsVoid = fn->getReturnType()->isVoidType();
    bindScalarParameters(fn,program.localEntries[current].parameters);
    if (projected) {
      const auto child = static_cast<unsigned>(program.slots.size());
      program.slots.push_back({"projected operand",Kind::Owner});
      heapFamily = program.slots.size();
      program.slots.push_back({"release family",Kind::Allocator});
      program.localEntries[current].consumedChild = ChildFormal{
          receiver->getFunctionScopeIndex(),0,projected->getFieldIndex(),child,heapFamily};
    }
    if (!body(fn) || !localCalls.empty()) return false;
    return true;
  }
  bool localBodies() {
    std::map<const FunctionDecl *,unsigned> entries;
    inLocalProvider = true;
    for (const auto& call : localCalls) {
      auto inserted = entries.emplace(call.provider,program.blocks.size());
      const unsigned entry = inserted.first->second;
      if (inserted.second) {
        current = fresh();
        if (call.provider == externalDeclaration) {
          const unsigned formal = program.slots.size();
          program.slots.push_back({"formal",Kind::Loan});
          program.localEntries.emplace(entry,LocalSignature{{{FormalUse::NullableShared,formal}}});
          externalEntries.emplace(call.provider,entry);
          // A feasible plain return cannot supply the scalar call result.
          program.blocks[call.site.block].instructions[call.site.instruction].a = entry;
          continue;
        }
        program.localEntries[entry].returnsVoid = call.provider->getReturnType()->isVoidType();
        auto &formals = program.localEntries[entry].parameters;
        bindScalarParameters(call.provider,formals);
        consumedMember = bound && bound->count(call.provider) ? bound->at(call.provider).consumedMember : nullptr;
        if (consumedMember) {
          projectedReceiver = bound->at(call.provider).exclusiveReceiver;
          const unsigned operand = program.slots.size();
          program.slots.push_back({"projected operand",Kind::Owner});
          program.localEntries[entry].consumedChild = ChildFormal{projectedReceiver->getFunctionScopeIndex(),
              0,consumedMember->getFieldIndex(),operand,heapFamily};
        }
        if (!body(call.provider)) return false;
        consumedMember = nullptr;
      }
      program.blocks[call.site.block].instructions[call.site.instruction].a = entry;
    }
    return true;
  }
  bool addParameter(const FunctionDecl *f, const ParmVarDecl *p) {
    if (!plainParameter(p)) return false;
    if (inspection && p == inspection->source) {
      unsigned slot = program.slots.size();
      slots.emplace(p, slot);
      program.slots.push_back({"arg" + std::to_string(p->getFunctionScopeIndex()), Kind::Loan});
      program.sharedInput = NullableSharedInput{p->getFunctionScopeIndex(),slot,
                                                project(inspection->field),inspection->onNull};
      return true;
    }
    const bool ownsInput = std::any_of(f->param_begin(), f->param_end(),
                                      [](auto *input) { return annotation(input) == "crust.own"; });
    if (!p->hasAttrs() && (ctx.hasSameType(p->getType(),ctx.IntTy) ||
        (ownsInput && !p->getType().hasQualifiers() &&
         (p->getType()->isIntegerType() || basePointer(p->getOriginalType())))))
      return true;
    if (annotation(p) == "crust.borrow" && annotation(f) == "crust.verified" &&
        basePointer(p->getOriginalType())) {
      unsigned base = program.slots.size(), loan = base + 1;
      program.slots.push_back({"frame" + std::to_string(base),Kind::Owner});
      program.slots.push_back({"arg" + std::to_string(p->getFunctionScopeIndex()),Kind::Loan});
      slots.emplace(p,loan);
      sharedFrames.emplace_back(base,loan);
      emit(Op::Alloc,base,0,p->getLocation());
      emit(Op::Shared,base,loan,p->getLocation());
      return true;
    }
    if (annotation(p) == "crust.own" && annotation(f) == "crust.verified" &&
        consumeBase(p->getOriginalType())) {
      unsigned slot = program.slots.size();
      slots.emplace(p, slot);
      program.slots.push_back({"arg" + std::to_string(p->getFunctionScopeIndex()), Kind::Owner});
      incomingOwners.push_back({f, p, ParameterEffect::Consume, Evidence::Definition});
      // Harness entry, not a C allocation. Instantiate a caller-supplied
      // distinct live default-family base with no children or active loans.
      emit(Op::Alloc, slot, 0, p->getLocation());
      return true;
    }
    if (annotation(p) != "crust.allocator" || !handle(p->getOriginalType()) ||
        !handle(p->getType()) || p->getName().empty())
      return false;
    allocators.emplace(p, static_cast<unsigned>(program.slots.size()));
    program.slots.push_back({p->getNameAsString(), Kind::Allocator});
    trust.insert(f->getNameAsString() + "." + p->getNameAsString() +
                 "=crust.allocator.valid_stable " +
                 p->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy()));
    return true;
  }
  llvm::json::Object entryContract(const FunctionDecl *fn) const {
    llvm::json::Array owners, loans;
    for (const auto &contract : incomingOwners) owners.push_back(static_cast<int64_t>(contract.position()));
    for (const auto *p : fn->parameters())
      if (annotation(p) == "crust.borrow") loans.push_back(static_cast<int64_t>(p->getFunctionScopeIndex()));
    return llvm::json::Object{{"consumes",std::move(owners)},{"shared",std::move(loans)},
        {"linkage",fn->getFormalLinkage()==Linkage::Internal ? "internal" : "external"},
        {"function",fn->getNameAsString()},
        {"signature", fn->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy())},
        {"family","default"},{"entry","distinct live bases without children or external loans; other pointer values independent"},
        {"cfg_entry","alloc instantiates supplied owners and private shared-loan frames"}};
  }
  const FieldDecl *consumedMember = nullptr;
  const ParmVarDecl *projectedReceiver = nullptr;
  struct FieldSlots { unsigned value; unsigned parentLoan; };
  std::map<const VarDecl *, FieldSlots> fields;
  std::set<const VarDecl *> interfaceLoans;
  const FunctionDecl *exportingFunction = nullptr;
  const FieldDecl *exportedField = nullptr;
  bool exportsNull = false;
  std::set<std::string> trust;
  unsigned current = 0;
  Result error;
  std::vector<std::pair<unsigned, unsigned>> loops; // condition, exit
  std::map<const LabelDecl *, unsigned> labels;
  bool condition(const Expr *e) const {
    auto *p = dyn_cast_or_null<ParmVarDecl>(binding(e));
    return p && ctx.hasSameType(p->getType(), ctx.IntTy);
  }
  unsigned line(SourceLocation s) const {
    return ctx.getSourceManager().getExpansionLineNumber(s);
  }
  bool fail(SourceLocation s, std::string why) {
    error = {"CR900", std::move(why), line(s)};
    return false;
  }
  unsigned fresh() {
    program.blocks.emplace_back();
    return static_cast<unsigned>(program.blocks.size() - 1);
  }
  void emit(Op op, unsigned a, unsigned b, SourceLocation loc) {
    program.blocks[current].instructions.push_back({op, a, b, line(loc)});
  }
  const VarDecl *moveSource(const Expr *e) {
    const auto *g = dyn_cast<GenericSelectionExpr>(operand(e));
    if (!g || !g->isExprPredicate() || g->getNumAssocs() != 1 ||
        g->getAssocTypeSourceInfos()[0] != nullptr)
      return nullptr;
    auto *src = binding(g->getResultExpr());
    return src && src == binding(g->getControllingExpr()) ? src : nullptr;
  }
  // One owning field of one direct local owner. The hidden exclusive loan
  // remains live across CFG edges for the entire occupancy of that field.
  FieldSlots *projectedField(const VarDecl *parent, const FieldDecl *field, QualType expected) {
    if (!field || !slots.count(parent) ||
        program.slots[slots.at(parent)].kind != Kind::Owner ||
        annotation(field) != "crust.own" || !handle(field->getType()) ||
        !ctx.hasSameType(field->getType(), expected) || hasOwnedField(expected))
      return nullptr;
    const RecordDecl *record = field->getParent();
    if (!record->isStruct() || record->hasAttrs() || field->isBitField() ||
        std::distance(record->field_begin(),record->field_end()) != 1 ||
        parent->getType()->getPointeeType()->getAsRecordDecl()->getCanonicalDecl() !=
            record->getCanonicalDecl())
      return nullptr;
    auto it = fields.find(parent);
    if (it == fields.end()) {
      const unsigned value = static_cast<unsigned>(program.slots.size());
      const std::string name = parent->getNameAsString() + "->" + field->getNameAsString();
      program.slots.push_back({name, Kind::Owner});
      program.slots.push_back({name + " parent loan", Kind::Loan});
      it = fields.emplace(parent, FieldSlots{value, value + 1}).first;
    }
    return &it->second;
  }
  FieldSlots *projectedField(const MemberExpr *member, QualType expected) {
    if (!member->isArrow()) return nullptr;
    return projectedField(binding(member->getBase()),dyn_cast<FieldDecl>(member->getMemberDecl()),
                          expected);
  }
  // Only named integer payload is exposed by this first-member projection.
  // Exclude nested pointers, callback capabilities, atomics and layout extensions.
  static bool plainIntegerField(const FieldDecl *field) {
    return field->getIdentifier() && !field->hasAttrs() && !field->isBitField() &&
           !field->getType().hasQualifiers() && field->getType()->isIntegerType();
  }
  bool interfacePlace(QualType expected, const UnaryOperator *address,
                      const VarDecl *&owner, const FieldDecl *&field) {
    const auto loc = address->getExprLoc();
    const auto *member = dyn_cast<MemberExpr>(operand(address->getSubExpr()));
    if (!member || !member->isArrow()) return fail(loc, "expected &owner->interface");
    owner = binding(member->getBase());
    field = dyn_cast<FieldDecl>(member->getMemberDecl());
    if (!slots.count(owner) || program.slots[slots.at(owner)].kind != Kind::Owner ||
        !field || !field->getIdentifier() || field->isBitField() ||
        annotation(field) != "crust.interface" || field->getType().hasQualifiers() ||
        !field->getType()->isStructureType() ||
        !ctx.hasSameType(expected, address->getType()))
      return fail(loc, "interface loan requires a direct owner and matching CR_INTERFACE member");
    const auto *parent = field->getParent();
    const auto *base = field->getType()->getAsRecordDecl()->getDefinition();
    if (!parent->isStruct() || parent->hasAttrs() || !parent->isCompleteDefinition() ||
        parent->field_empty() || *parent->field_begin() != field ||
        parent->getCanonicalDecl() != owner->getType()->getPointeeType()->getAsRecordDecl()->getCanonicalDecl() ||
        !base || !base->isStruct() || base->hasAttrs() || base->field_empty())
      return fail(loc, "interface must be the first embedded member of a complete plain struct");
    for (const auto *f : parent->fields())
      if (f != field && !plainIntegerField(f))
        return fail(loc, "unsupported parent field beside projected interface");
    for (const auto *f : base->fields())
      if (!plainIntegerField(f))
        return fail(loc, "interface payload requires plain unqualified integer fields");
    return true;
  }
  bool borrowInterface(const VarDecl *loan, const UnaryOperator *address) {
    const VarDecl *owner = nullptr;
    const FieldDecl *field = nullptr;
    if (!interfacePlace(loan->getType(), address, owner, field)) return false;
    const auto loc = address->getExprLoc();
    interfaceLoans.insert(loan);
    emit(annotation(loan) == "crust.borrow" ? Op::Shared : Op::Exclusive,
         slots.at(owner), slots.at(loan), loc);
    return true;
  }
  bool returnInterface(const ReturnStmt *ret) {
    const auto loc = ret->getBeginLoc();
    const auto *value = ret->getRetValue();
    if (!value) return fail(loc, "owning interface return requires a value");
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(value->IgnoreParens());
        cast && cast->getCastKind() == CK_NullToPointer) {
      const auto *zero = dyn_cast<IntegerLiteral>(operand(cast->getSubExpr()));
      if (!zero || !zero->getValue().isZero())
        return fail(loc, "expected a literal null return");
      emit(Op::ExportNull, 0, 0, loc);
      exportsNull = true;
    } else {
      const auto *address = dyn_cast<UnaryOperator>(operand(value));
      if (!address || address->getOpcode() != UO_AddrOf)
        return fail(loc, "expected return &owner->interface or return 0");
      const VarDecl *owner = nullptr;
      const FieldDecl *field = nullptr;
      if (!interfacePlace(exportingFunction->getReturnType(), address, owner, field))
        return false;
      const auto *parent = field->getParent();
      const auto *base = field->getType()->getAsRecordDecl();
      if (!parent->getIdentifier() || !base->getIdentifier() ||
          !parent->getDeclContext()->isTranslationUnit() || !base->getDeclContext()->isTranslationUnit() ||
          (exportedField && exportedField != field))
        return fail(loc, "interface result must have one named file-scope origin layout and member");
      exportedField = field;
      program.interfaceLayout = parent->getNameAsString();
      program.interfaceType = base->getNameAsString();
      program.interfaceMember = field->getNameAsString();
      if (allocators.empty()) emit(Op::Export, slots.at(owner), 0, loc);
      else emit(Op::ExportWith, slots.at(owner), allocators.begin()->second, loc);
    }
    current = fresh();
    return true;
  }
  llvm::json::Object interfaceSummary() const {
    llvm::json::Object family{{"kind", "default"}};
    if (!allocators.empty()) {
      const auto *parameter = cast<ParmVarDecl>(allocators.begin()->first);
      family = llvm::json::Object{{"kind", "parameter"}, {"name", parameter->getNameAsString()},
                {"index", static_cast<int64_t>(parameter->getFunctionScopeIndex())},
                {"lifetime", "stable_through_final_release"},
                {"type", parameter->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy())}};
    }
    return llvm::json::Object{{"kind", "owning_first_member"}, {"origin_struct", program.interfaceLayout},
              {"interface_struct", program.interfaceType}, {"member", program.interfaceMember},
              {"nullable", exportsNull}, {"nonnull_obligation", "release_enclosing_resource_once"},
              {"allocator", std::move(family)}};
  }
  bool installField(const MemberExpr *member, const VarDecl *local, SourceLocation loc) {
    if (!slots.count(local) || program.slots[slots.at(local)].kind != Kind::Owner)
      return fail(loc, "field installation requires an explicit move of a local owner");
    const auto *field = projectedField(member,local->getType());
    if (!field) return fail(loc, "expected a single matching CR_OWN field of a direct owner");
    emit(Op::Exclusive, slots.at(binding(member->getBase())), field->parentLoan, loc);
    emit(Op::Move, slots.at(local), field->value, loc);
    return true;
  }
  const MemberExpr *movedField(const Expr *e) const {
    const auto *g = dyn_cast<GenericSelectionExpr>(operand(e));
    if (!g || !g->isExprPredicate() || g->getNumAssocs() != 1 ||
        g->getAssocTypeSourceInfos()[0] != nullptr) return nullptr;
    const auto *selected = dyn_cast<MemberExpr>(operand(g->getResultExpr()));
    const auto *control = dyn_cast<MemberExpr>(operand(g->getControllingExpr()));
    if (!selected || !control || !control->isArrow() ||
        selected->getMemberDecl() != control->getMemberDecl() ||
        binding(selected->getBase()) != binding(control->getBase())) return nullptr;
    return selected;
  }
  bool deepDestroy(const CallExpr *c, const FunctionDecl *f, const VarDecl *dest) {
    const auto loc = c->getExprLoc();
    if (dest || c->getNumArgs() != 3 || !f->getReturnType()->isVoidType())
      return fail(loc, "deep release requires two allocator arguments and a moved parent");
    for (const auto *param : f->parameters())
      if (param->hasAttrs() || !handle(param->getOriginalType()))
        return fail(loc, "deep release requires plain typed pointer parameters");
    const auto *parentDomain = binding(c->getArg(0));
    const auto *childDomain = binding(c->getArg(1));
    const auto *parent = moveSource(c->getArg(2));
    if (!allocators.count(parentDomain) || !allocators.count(childDomain) ||
        !slots.count(parent) || !ctx.hasSameType(parentDomain->getType(),f->getParamDecl(0)->getType()) ||
        !ctx.hasSameType(childDomain->getType(),f->getParamDecl(1)->getType()) ||
        !ctx.hasSameType(parent->getType(),f->getParamDecl(2)->getType()))
      return fail(loc, "deep release requires matching allocator parameters and moved parent");
    const auto *record = parent->getType()->getPointeeType()->getAsRecordDecl()->getDefinition();
    if (!record || record->field_empty()) return fail(loc, "deep release requires a tracked field");
    const auto *field = *record->field_begin();
    const auto *projection = projectedField(parent, field, field->getType());
    if (!projection) return fail(loc, "deep release requires one non-nested owned field");
    emit(Op::DestroyWith, projection->value, allocators.at(childDomain), loc);
    emit(Op::End, projection->parentLoan, 0, loc);
    emit(Op::DestroyWith, slots.at(parent), allocators.at(parentDomain), loc);
    trust.insert(f->getNameAsString() + "=crust.field.consume_child_first " + field->getNameAsString());
    return true;
  }
  bool consumeArgument(const CallExpr *call, const FunctionContract &contract) {
    const auto *callee = contract.function;
    if (!basePointer(contract.parameter->getOriginalType()) && !handle(contract.parameter->getOriginalType())) return fail(call->getExprLoc(),"unsupported consuming pointer representation");
    if (contract.evidence != Evidence::Assumed || contract.effect != ParameterEffect::Consume ||
        contract.parameter->getDeclContext() != callee || call->getDirectCallee() != callee)
      return fail(call->getExprLoc(), "consuming call does not match the bound declaration");
    auto *actual = call->getArg(contract.position());
    QualType sourceType = contract.parameter->getType();
    if (const auto *cast = dyn_cast<ImplicitCastExpr>(actual->IgnoreParens());
        cast && cast->getCastKind() == CK_BitCast && ctx.hasSameType(sourceType,ctx.VoidPtrTy) &&
        ctx.hasSameType(cast->getType(),sourceType) && consumeBase(cast->getSubExpr()->getType())) {
      actual = cast->getSubExpr();
      sourceType = actual->getType();
    }
    const VarDecl *arg = moveSource(actual);
    if (!arg && !incomingOwners.empty()) arg = binding(actual);
    auto slot = slots.find(arg);
    if (slot == slots.end() || program.slots[slot->second].kind != Kind::Owner ||
        !ctx.hasSameType(arg->getType(),sourceType))
      return fail(call->getExprLoc(), "expected tracked owner of exact contract type");
    emit(Op::Destroy, slot->second, 0, call->getExprLoc());
    return true;
  }
  bool call(const CallExpr *c, const VarDecl *dest) {
    auto loc = c->getExprLoc();
    const auto *f = c->getDirectCallee();
    auto *ref = dyn_cast<DeclRefExpr>(operand(c->getCallee()));
    ParameterEffects formal;
    bool externalBinding = f && bound && bound->count(f->getCanonicalDecl()) && !f->hasBody();
    if (externalBinding) formal = bound->at(f->getCanonicalDecl());
    else if (!configured && f && annotation(f) == "crust.trust.destroy" && !f->hasBody() &&
             f->isFirstDecl() && f->getMostRecentDecl() == f && !f->isVariadic() &&
             f->getType()->getAs<FunctionProtoType>() && f->getReturnType()->isVoidType()) {
      for (auto *p : f->parameters()) {
        if (!plainParameter(p)) return fail(loc, "invalid consuming declarator");
        auto mode = annotation(p);
        if (mode == "crust.own") formal.consumes.push_back(p->getFunctionScopeIndex());
        else if (mode == "crust.borrow") formal.shared.push_back(p->getFunctionScopeIndex());
        else if (!mode.empty()) return fail(loc, "unsupported formal permission");
      }
    }
    if (!formal.consumes.empty()) {
      if (dest || !ref || ref->getDecl() != f || c->getNumArgs() != f->getNumParams())
        return fail(loc, "invalid declaration-bound consuming call");
      const auto &positions = formal.consumes;
      for (unsigned i = 0; i < c->getNumArgs(); ++i) {
        if (std::count(positions.begin(),positions.end(),i)) {
          if (!consumeArgument(c, {f, f->getParamDecl(i), ParameterEffect::Consume, Evidence::Assumed}))
            return false;
        } else if (std::count(formal.shared.begin(),formal.shared.end(),i)) {
          auto *arg = binding(c->getArg(i));
          auto found = slots.find(arg);
          if (found == slots.end() || program.slots[found->second].kind != Kind::Loan ||
              !basePointer(f->getParamDecl(i)->getOriginalType()) ||
              !ctx.hasSameType(arg->getType(), f->getParamDecl(i)->getType()))
            return fail(loc,"expected tracked borrow of exact type");
          emit(Op::Read,found->second,0,loc);
        } else {
          auto *arg = dyn_cast_or_null<ParmVarDecl>(binding(c->getArg(i)));
          if (!arg || arg->hasAttrs() || arg->getType().hasQualifiers() ||
              !ctx.hasSameType(arg->getType(), f->getParamDecl(i)->getType()))
            return fail(loc, "ordinary argument must be a plain parameter of matching type");
        }
      }
      auto description = trustDescription(f,"crust.trust.destroy",ctx);
      if (f->getNumParams() != 1) {
        for (unsigned i : formal.consumes) description += " consume=" + std::to_string(i);
        for (unsigned i : formal.shared) description += " shared=" + std::to_string(i);
      }
      trust.insert(description);
      return true;
    }
    if (configured) return fail(loc, "call outside bound external effects");
    auto summary = summaries.find(f);
    if (summary != summaries.end()) {
      if (dest || !ref || ref->getDecl() != f || c->getNumArgs() != f->getNumParams())
        return fail(loc, "expected direct call to verified static definition");
      for (const Expr *arg : c->arguments()) {
        auto *literal = dyn_cast<IntegerLiteral>(operand(arg));
        if (!condition(arg) && !(literal && ctx.hasSameType(literal->getType(),ctx.IntTy)))
          return fail(arg->getExprLoc(), "verified call requires int parameter or int literal");
      }
      // This checked summary has no effects on the caller's tracked places.
      trust.insert(summary->second.begin(), summary->second.end());
      return true;
    }
    std::string dispatch;
    if (!f) f = deepCallback(c->getCallee(),ctx,dispatch);
    const bool checkedReturn = returnDefinitions.count(f);
    if (!f || (dispatch.empty() && (!ref || ref->getDecl() != f)) || !f->isFirstDecl() ||
        f->getMostRecentDecl() != f || f->isVariadic() || !f->getType()->getAs<FunctionProtoType>() ||
        (!checkedReturn && (f->hasBody() || f->getStorageClass() == SC_Static)))
      return fail(loc, "expected one checked definition or explicit external contract declaration");
    for (const auto *param : f->parameters())
      if (!plainParameter(param))
        return fail(loc, "array, function and variably modified parameter declarators are unsupported");
    if (!dispatch.empty()) trust.insert(dispatch);
    auto effect = annotation(f);
    if (effect != "crust.trust.alloc.try_create" && effect != "crust.trust.alloc.destroy" &&
        effect != "crust.trust.alloc.deep_destroy") {
      if (hasOwnedField(f->getReturnType()))
        return fail(loc, "field-bearing parent requires shallow allocator creation");
      for (const auto *param : f->parameters())
        if (hasOwnedField(param->getType()))
          return fail(loc, "whole-parent operation requires shallow allocator release");
    }
    if (effect == "crust.trust.alloc.deep_destroy") {
      if (!deepDestroy(c, f, dest)) return false;
    } else if (effect == "crust.trust.alloc.try_create" || effect == "crust.trust.alloc.destroy") {
      const bool creating = effect == "crust.trust.alloc.try_create";
      if (c->getNumArgs() != (creating ? 1u : 2u) ||
          f->getParamDecl(0)->hasAttrs() || !handle(f->getParamDecl(0)->getOriginalType()))
        return fail(loc, "allocator contract requires a direct allocator pointer parameter");
      const auto *allocator = binding(c->getArg(0));
      auto domain = allocators.find(allocator);
      if (domain == allocators.end() ||
          !ctx.hasSameType(allocator->getType(), f->getParamDecl(0)->getType()))
        return fail(loc, "allocator argument requires a matching CR_ALLOCATOR parameter");
      if (creating) {
        if (!dest || program.slots[slots.at(dest)].kind != Kind::Owner ||
            !ctx.hasSameType(dest->getType(), f->getReturnType()))
          return fail(loc, "allocator creation requires a matching owner destination");
        unsigned next = fresh();
        auto &block = program.blocks[current];
        if (hasOwnedField(dest->getType()))
          trust.insert(f->getNameAsString() + "=crust.field.fresh_empty");
        block.guard = Guard::TryAllocWith;
        block.slot = slots.at(dest);
        block.allocator = domain->second;
        block.line = line(loc);
        block.successors = {next, next};
        current = next;
      } else {
        const auto *parameter = f->getParamDecl(1);
        if (dest || !f->getReturnType()->isVoidType() || parameter->hasAttrs() ||
            !handle(parameter->getOriginalType()))
          return fail(loc, "allocator destruction requires a void result and handle parameter");
        if (const auto *member = movedField(c->getArg(1))) {
          const auto *field = projectedField(member, parameter->getType());
          if (!field) return fail(loc, "unsupported projected owner release");
          emit(Op::DestroyWith, field->value, domain->second, loc);
          emit(Op::End, field->parentLoan, 0, loc);
        } else {
          const auto *owner = moveSource(c->getArg(1));
          if (!slots.count(owner) || program.slots[slots.at(owner)].kind != Kind::Owner ||
              !ctx.hasSameType(owner->getType(), parameter->getType()))
            return fail(loc, "allocator destruction requires an explicit move of the matching owner");
          if (hasOwnedField(owner->getType()))
            trust.insert(f->getNameAsString() + "=crust.field.shallow_release");
          emit(Op::DestroyWith, slots.at(owner), domain->second, loc);
        }
      }
    } else if (checkedReturn || effect == "crust.trust.return.shared" || effect == "crust.trust.return.mut") {
      const auto result = borrowedResult(f,ctx);
      if (!result || !dest || c->getNumArgs() != f->getNumParams() ||
          annotation(dest) != (result->shared ? "crust.borrow" : "crust.mut") ||
          !ctx.hasSameType(dest->getType(), f->getReturnType()))
        return fail(loc, "borrowed result requires one lifetime source and an exact loan mode and type");
      unsigned source = 0;
      std::vector<unsigned> temporaries;
      for (unsigned i = 0; i < c->getNumArgs(); ++i) {
        const auto *arg = c->getArg(i);
        const auto *param = f->getParamDecl(i);
        if (ctx.hasSameType(param->getOriginalType(),ctx.IntTy)) {
          const auto *literal = dyn_cast<IntegerLiteral>(operand(arg));
          if (!condition(arg) && !(literal && ctx.hasSameType(literal->getType(),ctx.IntTy)))
            return fail(loc, "borrowed call requires a direct int parameter or int literal");
          continue;
        }
        const auto *place = binding(arg);
        auto slot = slots.find(place);
        if (slot == slots.end() || !ctx.hasSameType(place->getType(),param->getOriginalType()))
          return fail(loc, "borrowed call requires exact direct tracked arguments");
        const auto kind = program.slots[slot->second].kind;
        if (kind != Kind::Owner && kind != Kind::Child && kind != Kind::Loan)
          return fail(loc, "invalid borrowed call permission");
        if (i == result->source) {
          source = slot->second;
        } else {
          const auto loan = static_cast<unsigned>(program.slots.size());
          program.slots.push_back({"call_borrow",Kind::Loan});
          emit(Op::Shared,slot->second,loan,loc);
          temporaries.push_back(loan);
        }
      }
      emit(result->shared ? Op::Shared : Op::Exclusive,source,slots.at(dest),loc);
      for (auto loan : temporaries) emit(Op::End,loan,0,loc);
      if (interfaceLoans.count(binding(c->getArg(result->source))))
        interfaceLoans.insert(dest);
    } else if (dest && effect == "crust.trust.try.create") {
      if (program.slots[slots.at(dest)].kind != Kind::Owner || c->getNumArgs() != 0 ||
          !ctx.hasSameType(dest->getType(), f->getReturnType()))
        return fail(loc, "nullable creation requires an owned result of the exact contract type");
      unsigned next = fresh();
      auto &block = program.blocks[current];
      block.guard = Guard::TryAlloc;
      block.slot = slots.at(dest);
      block.line = line(loc);
      block.successors = {next, next};
      current = next;
    } else if (dest && effect == "crust.trust.arena.alloc") {
      if (program.slots[slots.at(dest)].kind != Kind::Child ||
          c->getNumArgs() != 1 ||
          !ctx.hasSameType(dest->getType(), f->getReturnType()) ||
          f->getParamDecl(0)->hasAttrs())
        return fail(
            loc,
            "arena allocation requires a child result and one arena argument");
      auto *parent = binding(c->getArg(0));
      if (!slots.count(parent) ||
          program.slots[slots.at(parent)].kind != Kind::Region ||
          !ctx.hasSameType(parent->getType(), f->getParamDecl(0)->getType()))
        return fail(loc, "expected arena of exact contract type");
      emit(Op::RegionAlloc, slots.at(parent), slots.at(dest), loc);
    } else if (dest &&
               (effect == "crust.trust.create" ||
                effect == "crust.trust.arena.create") &&
               program.slots[slots.at(dest)].kind ==
                   (effect == "crust.trust.create" ? Kind::Owner
                                                   : Kind::Region) &&
               c->getNumArgs() == 0 &&
               ctx.hasSameType(dest->getType(), f->getReturnType())) {
      emit(Op::Alloc, slots.at(dest), 0, loc);
    } else {
      if (dest || c->getNumArgs() != 1 || !f->getReturnType()->isVoidType() ||
          !(handle(f->getParamDecl(0)->getType()) || (effect == "crust.trust.destroy" && basePointer(f->getParamDecl(0)->getType()))) ||
          f->getParamDecl(0)->hasAttrs())
        return fail(loc, "unsupported contract signature");
      Op op;
      const VarDecl *arg = binding(c->getArg(0));
      if (effect == "crust.trust.destroy") {
        if (!consumeArgument(c, {f, f->getParamDecl(0), ParameterEffect::Consume, Evidence::Assumed}))
          return false;
        trust.insert(trustDescription(f, effect, ctx));
        return true;
      }
      if (effect == "crust.trust.arena.destroy") {
        op = Op::Destroy;
        arg = moveSource(c->getArg(0));
      } else if (effect == "crust.trust.arena.reset")
        op = Op::Reset;
      else if (effect == "crust.trust.inspect")
        op = Op::Read;
      else if (effect == "crust.trust.mutate")
        op = Op::Write;
      else
        return fail(loc, "call has no supported explicit trusted contract");
      if (!slots.count(arg) ||
          !ctx.hasSameType(arg->getType(), f->getParamDecl(0)->getType()))
        return fail(loc, "expected tracked owner of exact contract type");
      auto kind = program.slots[slots.at(arg)].kind;
      if ((op == Op::Destroy &&
           kind != Kind::Region) ||
          (op == Op::Reset && kind != Kind::Region))
        return fail(loc, "contract incompatible with tracked resource kind");
      if (interfaceLoans.count(arg) && (op == Op::Read || op == Op::Write))
        trust.insert(f->getNameAsString() + (op == Op::Read ? "=crust.interface.read_subobject" :
                                                              "=crust.interface.write_subobject"));
      emit(op, slots.at(arg), 0, loc);
    }
    if (!checkedReturn) trust.insert(trustDescription(f,effect,ctx));
    return true;
  }
  bool init(const VarDecl *dest, const Expr *e) {
    if (auto *c = dyn_cast<CallExpr>(operand(e)))
      return call(c, dest);
    auto *src = moveSource(e);
    if (hasOwnedField(dest->getType()))
      return fail(e->getExprLoc(), "whole-parent moves require a field-aware transfer contract");
    if (!slots.count(src) || !ctx.hasSameType(src->getType(), dest->getType()))
      return fail(e->getExprLoc(),
                  "owner initialization requires creation or explicit move");
    emit(Op::Move, slots.at(src), slots.at(dest), e->getExprLoc());
    return true;
  }
  bool stmt(const Stmt *s, bool outer = false) {
    auto loc = s->getBeginLoc();
    if (closedScalar() && !isa<CompoundStmt,DeclStmt,BinaryOperator,CallExpr,IfStmt,ReturnStmt,GenericSelectionExpr>(s) &&
        !((exportEntry || (consumedEntry && (consumedEntry->borrow || !consumedEntry->inputs.empty()))) &&
          isa<CStyleCastExpr>(s)))
      return fail(loc,"unsupported executable statement in closed invocation");
    if (auto *cast = dyn_cast<CStyleCastExpr>(s); cast && cast->getCastKind() == CK_ToVoid) {
      // S1-A: `(void)g(…)`, a direct call of a declared callee with its result discarded: the same application
      // as the call statement (every outcome class applied; nothing about the result is used).
      if (auto *c = dyn_cast<CallExpr>(cast->getSubExpr()->IgnoreParens()); c && directCallee(c))
        return dispatchStatement(c);
      auto *p = dyn_cast_or_null<ParmVarDecl>(binding(cast->getSubExpr()));
      if (exportEntry && p && exportEntry->discarded.count(p->getFunctionScopeIndex()) &&
          p->getType()->isPointerType() && !p->getType().hasQualifiers())
        return true;
      // A borrowed receiver discarded by a void cast: no operation on the lent record.
      if (consumedEntry && consumedEntry->borrow && p && p->getFunctionScopeIndex() == consumedEntry->receiver &&
          !p->getType().hasQualifiers())
        return true;
      // A declared provider formal (M2a), discarded: no operation.
      if (consumedEntry && p && std::any_of(consumedEntry->inputs.begin(), consumedEntry->inputs.end(),
                                            [&](const auto &in) { return in.first == p->getFunctionScopeIndex(); }))
        return true;
      if (consumedEntry) return fail(loc, "discard of a provider formal outside its admitted use");
      if (!p || p->hasAttrs() || p->getType().hasQualifiers() ||
          !(p->getType()->isIntegerType() || basePointer(p->getType())))
        return fail(loc, "discard requires an ordinary nonvolatile parameter");
      return true;
    }
    if (auto *b = dyn_cast<CompoundStmt>(s)) {
      const Stmt *previous = nullptr;
      for (auto *item : b->body()) {
        // M2c: a record provider's size_t value local is no owner and may be declared in a nested scope.
        const auto *decl = dyn_cast<DeclStmt>(item);
        const auto *var = decl && decl->isSingleDecl() ? dyn_cast<VarDecl>(decl->getSingleDecl()) : nullptr;
        const bool valueLocal = providerArithmetic() && var && ctx.hasSameType(var->getType(), ctx.getSizeType());
        // M3: a resize result may be declared in a nested scope.
        const bool resized = var && var->hasInit() && resizeCall(var->getInit());
        if (decl && !outer && !valueLocal && !resized)
          return fail(item->getBeginLoc(),
                      "owners require function-body scope");
        // M3: the statement after a resize is its null test, which returns.
        if (resizeResult && previous && isa<DeclStmt>(previous) && !resizeFailureShape(item,resizeResult))
          return fail(item->getBeginLoc(),"a resize result must be tested by the next statement, `if (!x) return ...;`");
        if (resizeResult && previous && isa<DeclStmt>(previous)) resizeResult = nullptr;
        if (!stmt(item))
          return false;
        previous = resized ? item : nullptr;
      }
      if (previous) return fail(b->getEndLoc(),"a resize result must be tested by the next statement");
      return true;
    }
    if (auto *d = dyn_cast<DeclStmt>(s)) {
      auto *v =
          d->isSingleDecl() ? dyn_cast<VarDecl>(d->getSingleDecl()) : nullptr;
      // L3d: `T *x = PATH;` a single-assignment, non-escaping local naming a path prefix's value (its
      // stability is checked over the whole body at binding). It emits no operation.
      if (v && consumedEntry && !consumedEntry->path.empty() && v->hasInit() && !v->hasAttrs() &&
          v->getStorageClass() == SC_None && !v->getType().hasQualifiers() && v->getType()->isPointerType())
        if (const auto k = pathLevel(v->getInit()); k && *k > 0) {
          const QualType expected = *k == consumedEntry->path.size()
              ? ctx.getPointerType(consumedEntry->firstMember->getType())
              : ctx.getPointerType(consumedEntry->path[*k - 1].target);
          if (!ctx.hasSameType(v->getType(), expected))
            return fail(loc,"an access-path local's type differs from the path's");
          pathLocals[v] = *k;
          return true;
        }
      if (closedScalar()) {
        if (v && !v->hasInit() && !v->hasAttrs() && v->getStorageClass() == SC_None && consumedEntry &&
            providerArithmetic() && ctx.hasSameType(v->getType(), ctx.getSizeType()) && !v->getType().hasQualifiers()) {
          // M2d: `size_t x;` declares an unassigned scalar local; reading it before an assignment
          // is rejected by both engines (CR001).
          valueLocals[v] = static_cast<unsigned>(program.slots.size());
          program.slots.push_back({v->getNameAsString(),Kind::Extent});
          return true;
        }
        if (!v || v->hasAttrs() || v->getStorageClass()!=SC_None || !v->hasInit())
          return fail(loc,"expected plain initialized automatic declaration");
        if (consumedEntry && providerArithmetic() && ctx.hasSameType(v->getType(), ctx.getSizeType()) &&
            !v->getType().hasQualifiers()) {
          // M2b: `size_t x = r->m;` with m a declared entry scalar: the local denotes m's entry
          // symbol, a claim both engines check against m's current cell.
          const auto *load = dyn_cast<ImplicitCastExpr>(v->getInit()->IgnoreParens());
          const auto *member = load && load->getCastKind() == CK_LValueToRValue ?
              dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *field = member ? dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
          if (const auto *b = dyn_cast<BinaryOperator>(v->getInit()->IgnoreParens());
              b && (b->getOpcode() == BO_Add || b->getOpcode() == BO_Sub || b->getOpcode() == BO_Mul ||
                    b->getOpcode() == BO_Div)) {
            // M2c/M2d: `size_t x = a + b;` (or -, *, /) names the checked result's local.
            const auto result = providerValue(v->getInit());
            if (!result || !result->slot) return fail(loc,"unsupported size_t local initializer");
            valueLocals[v] = static_cast<unsigned>(result->value);
            return true;
          }
          if (!field || !member->isArrow() || binding(member->getBase()) != consumedRecordVar || !entrySymbols.count(field)) {
            // M2d: any other provider value initializes x's own local, as an assignment would.
            if (!field) {
              if (const auto value = providerValue(v->getInit())) {
                const auto slot = static_cast<unsigned>(program.slots.size());
                program.slots.push_back({v->getNameAsString(),Kind::Extent});
                valueLocals[v] = slot;
                return providerAssignOperand(slot,*value,loc);
              }
            }
            return fail(loc,"unsupported size_t local initializer");
          }
          const auto slot = static_cast<unsigned>(program.slots.size());
          program.slots.push_back({v->getNameAsString(),Kind::Extent});
          valueLocals[v] = slot;
          const unsigned loan = program.slots.size();
          program.slots.push_back({"reader",Kind::Loan});
          emit(Op::Shared,slots.at(consumedRecordVar),loan,loc);
          emit(Op::LoadValue,loan,slot,loc);
          auto &i = program.blocks[current].instructions.back();
          i.projection = IntProjection{program.integerRecord->record,memberOrdinal(field),0,ctx.getFieldOffset(field),"value"};
          i.literal = entrySymbols.at(field);
          emit(Op::End,loan,0,loc);
          return true;
        }
        if (exportEntry && ctx.hasSameType(v->getType(), ctx.getSizeType()) && !v->getType().hasQualifiers()) {
          // A size_t scalar local denotes an immutable symbol: an extent literal, another
          // local's symbol, or the token of the one converted input.
          const auto slot = static_cast<unsigned>(program.slots.size());
          if (const auto *cast = dyn_cast<CStyleCastExpr>(v->getInit()->IgnoreParens());
              cast && cast->getCastKind() == CK_PointerToIntegral) {
            const auto *param = dyn_cast_or_null<ParmVarDecl>(binding(cast->getSubExpr()));
            if (!param || !exportEntry->input || param->getFunctionScopeIndex() != *exportEntry->input ||
                !ctx.hasSameType(cast->getType(), ctx.getSizeType()))
              return fail(loc,"unsupported converted input");
            program.slots.push_back({v->getNameAsString(),Kind::Extent});
            const auto token = static_cast<unsigned>(program.slots.size());
            program.slots.push_back({"input",Kind::Symbol});
            program.tokens[token] = program.sizeBits;
            valueLocals[v] = slot;
            emit(Op::ValueInput,slot,token,loc);
            return true;
          }
          program.slots.push_back({v->getNameAsString(),Kind::Extent});
          valueLocals[v] = slot;
          if (const auto c = sizeConstant(v->getInit())) { emit(Op::ValueSet,slot,literalSymbol(*c),loc); return true; }
          if (const auto w = valueOperand(v->getInit())) { emit(Op::ValueSet,slot,*w,loc); return true; }
          return fail(loc,"unsupported size_t local initializer");
        }
        if (v->getType()->isStructureType())
          if (const auto *prim = interfaceFor(descriptorRecord(v->getType())))
            return declareDescriptor(v,*prim);
        if (consumedEntry && !consumedRecordVar)
          if (const auto *cast = dyn_cast<CStyleCastExpr>(v->getInit()->IgnoreParens())) {
            // P2: `T *r = (T *)receiver;` names the premised container record. It creates
            // no resource: r and the receiver designate the one entry record.
            const auto *ref = dyn_cast<DeclRefExpr>(cast->getSubExpr()->IgnoreParenImpCasts());
            if (cast->getCastKind() != CK_BitCast || !ref || ref->getDecl() != consumedReceiver ||
                !v->getType()->isPointerType() || v->getType().hasQualifiers() ||
                !ctx.hasSameType(v->getType()->getPointeeType(),consumedEntry->containerType))
              return fail(loc,"unsupported consumed receiver downcast");
            slots.emplace(v,consumedRoot);
            instanceRecords[v].push_back({consumedEntry->container,designation[consumedReceiver].value_or(0),std::nullopt,""});
            fieldReferences[{v,consumedEntry->descriptor}] = consumedReceiver;
            consumedRecordVar = v;
            return true;
          }
        if (const auto *c = acquisitionCall(v->getInit())) return acquireInto(v,c);
        if (const auto *c = resizeCall(v->getInit())) return resizeInto(v,c);
        if (const auto child = ownedChild(v->getInit())) {
          // Extraction: the local becomes the owner and the field is vacated.
          if (!v->getType()->isObjectPointerType() || v->getType().hasQualifiers() ||
              !ctx.hasSameType(v->getType(),operand(v->getInit())->getType()))
            return fail(loc,"extraction requires an unqualified local of the member type");
          slots.emplace(v,static_cast<unsigned>(program.slots.size()));
          program.slots.push_back({v->getNameAsString(),Kind::Owner});
          emit(Op::Move,*child,slots.at(v),loc);
          return true;
        }
        if (v->getType()->isPointerType() && !v->getType().hasQualifiers())
          if (const auto *prim = interfaceFor(descriptorRecord(v->getType()->getPointeeType()))) {
            // A local pointer to descriptor storage, copied from a descriptor
            // operand or a descriptor member: an alias of that storage.
            const auto *storage = evalDescriptor(v->getInit(),prim->record);
            if (!storage) return fail(loc,"unsupported allocator descriptor pointer initializer");
            descriptorAliases[v] = storage;
            return true;
          }
        if (v->getType()->isPointerType()) {
          const auto pointee = v->getType()->getPointeeType();
          if (!pointee.isConstQualified()) return recordAllocation(v);
          const auto *conversion = dyn_cast<ImplicitCastExpr>(v->getInit()->IgnoreParens());
          const auto *source = conversion && conversion->getCastKind() == CK_NoOp ?
              binding(conversion->getSubExpr()) : nullptr;
          if (!integerRecord || pointee.getQualifiers() != Qualifiers::fromCVRMask(Qualifiers::Const) ||
              pointee->getAsRecordDecl() != integerRecord || !slots.count(source) ||
              program.slots[slots.at(source)].kind != Kind::Owner ||
              !source->getType()->isPointerType() ||
              source->getType()->getPointeeType()->getAsRecordDecl() != integerRecord)
            return fail(loc,"shared initializer requires a compatible live owner");
          const auto loan = static_cast<unsigned>(program.slots.size());
          program.slots.push_back({"reader",Kind::Loan});
          slots.emplace(v,loan);
          emit(Op::Shared,slots.at(source),loan,loc);
          return true;
        }
        auto val = scalarValue(v->getInit());
        if (!val || !ctx.hasSameType(v->getType(),ctx.IntTy)) return fail(loc,"unsupported scalar initializer");
        scalarLocals.emplace(v,*val);
        return true;
      }
      auto mode = v ? annotation(v) : "";
      bool loan = mode == "crust.borrow" || mode == "crust.mut";
      if (!v ||
          (!loan && mode != "crust.own" && mode != "crust.arena" &&
           mode != "crust.child") ||
          v->getStorageClass() != SC_None || !handle(v->getType()) ||
          v->getType()->isVariablyModifiedType())
        return fail(loc, "expected plain automatic owner handle");
      if (hasOwnedField(v->getType()) && mode != "crust.own")
        return fail(loc, "struct with an owned field requires a direct owner place");
      slots.emplace(v, static_cast<unsigned>(program.slots.size()));
      program.slots.push_back(
          {v->getNameAsString(), loan                    ? Kind::Loan
                                 : mode == "crust.arena" ? Kind::Region
                                 : mode == "crust.child" ? Kind::Child
                                                         : Kind::Owner});
      if (loan) {
        if (v->hasInit())
          if (auto *c = dyn_cast<CallExpr>(operand(v->getInit())))
            return call(c,v);
        if (v->hasInit()) {
          if (const auto *address = dyn_cast<UnaryOperator>(operand(v->getInit()));
              address && address->getOpcode() == UO_AddrOf)
            return borrowInterface(v,address);
          if (const auto *member = dyn_cast<MemberExpr>(operand(v->getInit()))) {
            const auto *field = projectedField(member, v->getType());
            if (!field) return fail(loc, "loan requires a matching installed field");
            emit(mode == "crust.borrow" ? Op::Shared : Op::Exclusive,
                 field->value, slots.at(v), loc);
            return true;
          }
        }
        auto *owner = v->hasInit() ? binding(v->getInit()) : nullptr;
        if (!slots.count(owner) ||
            (program.slots[slots.at(owner)].kind != Kind::Owner &&
             program.slots[slots.at(owner)].kind != Kind::Child &&
             program.slots[slots.at(owner)].kind != Kind::Loan) ||
            !ctx.hasSameType(v->getType(), owner->getType()))
          return fail(loc, "loan requires a tracked owner of matching type");
        if (interfaceLoans.count(owner)) interfaceLoans.insert(v);
        emit(mode == "crust.borrow" ? Op::Shared : Op::Exclusive,
             slots.at(owner), slots.at(v), loc);
        return true;
      }
      return !v->hasInit() || init(v, v->getInit());
    }
    if (auto *marker = dyn_cast<GenericSelectionExpr>(
            isa<Expr>(s) ? operand(cast<Expr>(s)) : s)) {
      if (!marker->isExprPredicate() || marker->getNumAssocs() != 1 ||
          marker->getAssocTypeSourceInfos()[0] != nullptr)
        return fail(loc, "invalid static end marker");
      const auto *selected = dyn_cast<CStyleCastExpr>(operand(marker->getResultExpr()));
      const auto *zero = selected ? dyn_cast<IntegerLiteral>(operand(selected->getSubExpr())) : nullptr;
      auto *v = binding(marker->getControllingExpr());
      if (isa_and_nonnull<ParmVarDecl>(v) || !selected || selected->getCastKind() != CK_ToVoid || !zero || !zero->getValue().isZero() ||
          !slots.count(v) || program.slots[slots.at(v)].kind != Kind::Loan)
        return fail(loc, "end requires a tracked loan and an inert result");
      emit(Op::End, slots.at(v), 0, loc);
      return true;
    }
    if (auto *c = dyn_cast<CallExpr>(s)) {
      if (!c->getDirectCallee() && consumedEntry && !consumedEntry->interfaceSlots.empty()) return dispatchStatement(c);
      if (directCallee(c)) return dispatchStatement(c);  // M1: a direct call of a declared callee
      if (!closedScalar()) return call(c,nullptr);
      if (c->getType()->isVoidType() && bound && bound->count(c->getDirectCallee()) &&
          bound->at(c->getDirectCallee()).exclusiveReceiver) {
        return lowerCallSite(c).has_value() || fail(c->getExprLoc(),"unsupported void provider call");
      }
      if (const auto *prim = primitive(c,false)) return releaseThrough(c,*prim);
      if (c->getDirectCallee() && (c->getDirectCallee()->getBuiltinID() == Builtin::BImemcpy ||
                                   c->getDirectCallee()->getBuiltinID() == Builtin::BI__builtin___memcpy_chk))
        return copyInto(c);
      if (!libraryCall(c,Builtin::BIfree) || c->getNumArgs()!=1) return fail(loc,"unsupported call effect");
      auto *conv = dyn_cast<ImplicitCastExpr>(c->getArg(0));
      if (consumedMember) {
        const auto *load = conv && conv->getCastKind() == CK_BitCast ?
            dyn_cast<ImplicitCastExpr>(conv->getSubExpr()->IgnoreParens()) : nullptr;
        const auto *member = load && load->getCastKind() == CK_LValueToRValue ?
            dyn_cast<MemberExpr>(load->getSubExpr()->IgnoreParens()) : nullptr;
        if (!member || !member->isArrow() || member->getMemberDecl() != consumedMember ||
            binding(member->getBase()) != projectedReceiver)
          return fail(loc,"release operand differs from declared receiver member");
        const auto& formal = program.localEntries.rbegin()->second.consumedChild;
        if (!formal) return fail(loc,"missing projected consumption premise");
        emit(Op::DestroyWith,formal->operandSlot,formal->allocatorSlot,c->getExprLoc());
        return true;
      }
      auto *owner = conv && conv->getCastKind()==CK_BitCast ? binding(conv->getSubExpr()) : nullptr;
      if (conv && conv->getCastKind()==CK_BitCast) {
        const auto *field = receiverField(conv->getSubExpr());
        if (field && ownedFieldSlots.count(field)) {
          emit(Op::DestroyWith,ownedFieldSlots.at(field),heapFamily,loc);
          return true;
        }
      }
      if (!slots.count(owner)) return fail(loc,"release requires a tracked allocation base");
      emit(Op::DestroyWith,slots.at(owner),heapFamily,loc);
      return true;
    }
    if (auto *b = dyn_cast<BinaryOperator>(s)) {
      // E2: a declared write of an integer member of a path object (disjoint from the path's storage, checked
      // when the contract was read): a literal or a value formal; no operation (the model has no such storage).
      if (b->getOpcode() == BO_Assign && consumedEntry && !consumedEntry->accesses.empty() && declaredWrite(b->getLHS())) {
        const Expr *v = b->getRHS()->IgnoreParenImpCasts();
        if (const auto *u = dyn_cast<UnaryOperator>(v); u && u->getOpcode() == UO_Minus)
          v = u->getSubExpr()->IgnoreParenImpCasts();
        bool ok = isa<IntegerLiteral>(v);
        if (const auto *d = dyn_cast<DeclRefExpr>(v))
          if (const auto *pv = dyn_cast<ParmVarDecl>(d->getDecl()))
            ok = consumedEntry->valueFormals.count(pv->getFunctionScopeIndex()) > 0;
        if (!ok) return fail(loc, "unsupported member write value");
        return true;
      }
      if (closedScalar() && consumedEntry && providerArithmetic() && b->isCompoundAssignmentOp())
        return b->getOpcode() == BO_AddAssign ? compoundAdd(b,loc)
                                              : fail(loc,"unsupported compound assignment operator");
      if (closedScalar() && b->getOpcode() == BO_Assign && consumedEntry && providerArithmetic())
        if (const auto *ref = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParens()))
          if (const auto *v = dyn_cast<VarDecl>(ref->getDecl()); v && !isa<ParmVarDecl>(v) && valueLocals.count(v))
            return providerAssign(valueLocals.at(v),b->getRHS(),loc);
      if (closedScalar() && b->getOpcode() == BO_Assign && exportEntry) {
        if (const auto *ref = dyn_cast<DeclRefExpr>(b->getLHS()->IgnoreParens())) {
          const auto *v = dyn_cast<VarDecl>(ref->getDecl());
          if (v && valueLocals.count(v)) {
            if (const auto w = valueOperand(b->getRHS())) { emit(Op::ValueSet,valueLocals.at(v),*w,loc); return true; }
            if (const auto c = sizeConstant(b->getRHS())) { emit(Op::ValueSet,valueLocals.at(v),literalSymbol(*c),loc); return true; }
            return fail(loc,"unsupported scalar local assignment");
          }
        }
        // `r->m.f = function;`: a static function designator into a flattened member.
        if (const auto *inner = dyn_cast<MemberExpr>(b->getLHS()->IgnoreParens()); inner && !inner->isArrow()) {
          const auto *outer = dyn_cast<MemberExpr>(inner->getBase()->IgnoreParens());
          const auto *of = outer && outer->isArrow() ? dyn_cast<FieldDecl>(outer->getMemberDecl()) : nullptr;
          const auto *inf = dyn_cast<FieldDecl>(inner->getMemberDecl());
          const auto *owner = outer ? binding(outer->getBase()) : nullptr;
          if (!of || !inf || !owner || !slots.count(owner) || !instanceRecords.count(owner))
            return fail(loc,"unsupported nested member store");
          if (!bindInstanceRecord(outer)) return false;
          const auto ord = designatorOrdinals.find({of,inf});
          const auto *decay = dyn_cast<ImplicitCastExpr>(b->getRHS()->IgnoreParens());
          const auto *fref = decay && decay->getCastKind() == CK_FunctionToPointerDecay ?
              dyn_cast<DeclRefExpr>(decay->getSubExpr()->IgnoreParens()) : nullptr;
          const auto *target = fref ? dyn_cast<FunctionDecl>(fref->getDecl()) : nullptr;
          if (ord == designatorOrdinals.end() || !target || !ctx.hasSameType(inf->getType(),decay->getType()))
            return fail(loc,"unsupported function member store");
          const auto id = designatorIds.emplace(target->getCanonicalDecl(),designatorIds.size()).first->second;
          program.designators[id] = target->getNameAsString();
          emit(Op::StoreFunction,slots.at(owner),0,loc);
          auto& store = program.blocks[current].instructions.back();
          store.projection = IntProjection{program.integerRecord->record,ord->second,0,
                                           ctx.getFieldOffset(of) + ctx.getFieldOffset(inf),"fn"};
          store.literal = static_cast<std::int64_t>(id);
          trust.insert("designator " + std::to_string(id) + "=" + target->getNameAsString() +
                       ": the stored address of this function; that later dispatch reaches it is not established");
          return true;
        }
      }
      if (closedScalar() && b->getOpcode() == BO_Assign) {
        if (const auto *d = descriptorPlace(b->getLHS())) return assignDescriptor(d,b);
        if (const auto child = ownedChild(b->getLHS())) {
          const auto *member = cast<MemberExpr>(operand(b->getLHS())->IgnoreParenImpCasts());
          const auto *field = cast<FieldDecl>(member->getMemberDecl());
          if (const auto *c = acquisitionCall(b->getRHS()))
            return acquireInto(nullptr,c,*child,OwnedFieldDestination{program.aggregate->root,
                               program.integerRecord->record,memberOrdinal(field)});
          if (const auto value = pointerConstant(b->getRHS()); value && !*value) {
            emit(Op::SetNull,*child,0,loc);
            return true;
          }
          const auto *local = binding(b->getRHS());
          if (local && slots.count(local) && program.slots[slots.at(local)].kind == Kind::Owner &&
              !instanceRecords.count(local) && ctx.hasSameType(operand(b->getRHS())->getType(),field->getType())) {
            emit(Op::Move,slots.at(local),*child,loc);
            return true;
          }
          return fail(loc,"unsupported owned member operand");
        }
        if (const auto *c = acquisitionCall(b->getRHS()); c && isa<DeclRefExpr>(b->getLHS()->IgnoreParens()) &&
            slots.count(binding(b->getLHS())))
          return acquireInto(binding(b->getLHS()),c);
      }
      if (closedScalar()) {
        auto *member = dyn_cast<MemberExpr>(b->getLHS());
        if (const auto *dst = receiverField(b->getLHS()); dst && b->getOpcode() == BO_Assign)
          return allocateField(dst,b->getRHS());
        if (const auto *child = scalarChild(b->getLHS()); child && b->getOpcode() == BO_Assign) {
          auto rhs = scalarValue(b->getRHS());
          if (!rhs) return fail(loc,"unsupported root scalar assignment conversion");
          emit(Op::StoreRoot,ownedFieldSlots.at(child),0,loc);
          auto& op = program.blocks[current].instructions.back();
          op.rootScalar = rootPlace(child);
          op.value = *rhs;
          return true;
        }
        if (!bindInstanceRecord(b->getLHS())) return false;
        if (const auto *field = member && member->isArrow() && slots.count(binding(member->getBase())) ?
                dyn_cast<FieldDecl>(member->getMemberDecl()) : nullptr;
            field && field->getParent() == integerRecord && descriptorMember(field) && b->getOpcode() == BO_Assign) {
          const auto *record = descriptorRecord(field->getType()->getPointeeType());
          const auto *storage = evalDescriptor(b->getRHS(),record);
          if (!storage) return fail(loc,"unsupported descriptor member operand");
          emit(Op::StoreDescriptor,slots.at(binding(member->getBase())),descriptorSlots.at(storage),loc);
          program.blocks[current].instructions.back().projection = descriptorProjection(field);
          fieldReferences[{binding(member->getBase()),field}] = storage;
          return true;
        }
        if (const auto *pointer = pointerMember(member); pointer && b->getOpcode() == BO_Assign) {
          const auto value = pointerConstant(b->getRHS());
          if (!value) return fail(loc,"unsupported pointer member operand");
          emit(Op::StorePointer,slots.at(binding(member->getBase())),0,loc);
          auto& store = program.blocks[current].instructions.back();
          store.projection = pointerProjection(pointer);
          store.literal = *value ? 1 : 0;
          return true;
        }
        if ((exportEntry || (consumedEntry && !entrySymbols.empty())) && b->getOpcode() == BO_Assign)
          if (const auto w = valueOperand(b->getRHS())) {
            const auto *wide = wideIntegerMember(member);
            if (!wide || !ctx.hasSameType(wide->getType(),ctx.getSizeType()))
              return fail(loc,"value store requires a size_t member");
            emit(Op::StoreValue,slots.at(binding(member->getBase())),*w,loc);
            program.blocks[current].instructions.back().projection =
                IntProjection{program.integerRecord->record,memberOrdinal(wide),0,ctx.getFieldOffset(wide),"value"};
            return true;
          }
        if (const auto *wide = wideIntegerMember(member); wide && !integerMember(member) && b->getOpcode() == BO_Assign) {
          // An int operand implicitly converted to the member type.
          const auto *conversion = dyn_cast<ImplicitCastExpr>(b->getRHS()->IgnoreParens());
          if (!conversion || conversion->getCastKind() != CK_IntegralCast)
            return fail(loc,"unsupported converted assignment operand");
          auto val = scalarValue(conversion->getSubExpr());
          if (!val) return fail(loc,"unsupported converted assignment operand");
          emit(Op::StoreMember,slots.at(binding(member->getBase())),0,loc);
          auto& store = program.blocks[current].instructions.back();
          store.projection = project(wide);
          store.value = *val;
          return true;
        }
        auto *field = integerMember(member);
        if (!field || b->getOpcode()!=BO_Assign) return fail(loc,"unsupported destination place");
        auto val = scalarValue(b->getRHS());
        if (!val) return fail(loc,"unsupported converted assignment operand");
        emit(Op::StoreMember,slots.at(binding(member->getBase())),0,loc);
        auto& store = program.blocks[current].instructions.back();
        store.projection = project(field);
        store.value = *val;
        return true;
      }
      if (b->getOpcode() == BO_Assign)
        if (const auto *member = dyn_cast<MemberExpr>(operand(b->getLHS())))
          return installField(member, moveSource(b->getRHS()), loc);
      auto *dest = binding(b->getLHS());
      if (b->getOpcode() == BO_Assign && slots.count(dest))
        return init(dest, b->getRHS());
    }
    if (auto *i = dyn_cast<IfStmt>(s)) {
      // A conjunction's inner blocks precede both arms, so every edge points forward.
      pendingMids.clear();
      if (exportEntry || providerArithmetic())
        for (unsigned k = conjunctions(i->getCond()); k; --k) pendingMids.push_back(fresh());
      unsigned yes = fresh(), no = fresh(), join = closedScalar() ? 0 : fresh();
      if (!branchOn(i->getCond(),yes,no)) return false;
      current = yes;
      if (!stmt(i->getThen()))
        return false;
      const auto thenExit = current;
      current = no;
      if (i->getElse() && !stmt(i->getElse()))
        return false;
      if (closedScalar()) join = fresh();
      program.blocks[thenExit].successors = {join};
      program.blocks[current].successors = {join};
      current = join;
      return true;
    }
    if (auto *w = dyn_cast<WhileStmt>(s)) {
      if (!condition(w->getCond()))
        return fail(loc, "condition requires a plain int parameter");
      unsigned head = fresh(), body = fresh(), after = fresh();
      program.blocks[current].successors = {head};
      program.blocks[head].successors = {body, after};
      current = body;
      loops.emplace_back(head, after);
      if (!stmt(w->getBody()))
        return false;
      loops.pop_back();
      program.blocks[current].successors = {head};
      current = after;
      return true;
    }
    if ((isa<BreakStmt>(s) || isa<ContinueStmt>(s)) && !loops.empty()) {
      program.blocks[current].successors = {
          isa<BreakStmt>(s) ? loops.back().second : loops.back().first};
      current = fresh();
      return true;
    }
    if (auto *g = dyn_cast<GotoStmt>(s)) {
      auto *label = g->getLabel();
      if (!ctx.getSourceManager().isBeforeInTranslationUnit(
              loc, label->getStmt()->getBeginLoc()))
        return fail(loc, "only forward cleanup jumps are supported");
      auto it = labels.find(label);
      if (it == labels.end())
        it = labels.emplace(label, fresh()).first;
      program.blocks[current].successors = {it->second};
      current = fresh();
      return true;
    }
    if (auto *l = dyn_cast<LabelStmt>(s)) {
      auto it = labels.find(l->getDecl());
      if (it == labels.end())
        it = labels.emplace(l->getDecl(), fresh()).first;
      program.blocks[current].successors = {it->second};
      current = it->second;
      return stmt(l->getSubStmt());
    }
    if (auto *r = dyn_cast<ReturnStmt>(s)) {
      if (exportEntry) return exportReturn(r);
      if (closedScalar() || inspection) {
        if (!r->getRetValue()) {
          if (!consumedEntry && (!inLocalProvider || program.localEntries.empty() ||
                                 !program.localEntries.rbegin()->second.returnsVoid))
            return fail(loc,"missing scalar return");
          current = fresh();
          return true;
        }
        return scalarExit(r->getRetValue(),loc);
      }
      if (exportingFunction) return returnInterface(r);
      if (!r->getRetValue()) {
        current = fresh();
        return true;
      }
    }
    return fail(loc, "unsupported statement or expression: " +
                         std::string(s->getStmtClassName()));
  }
};
} // namespace

