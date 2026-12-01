#include "../kernel/kernel.hpp"
#include "database.hpp"
#include "llvm/Support/FileSystem.h"
#include "headers.hpp"
#include "llvm/Support/SHA256.h"
#include "llvm/ADT/StringExtras.h"
#include "clang/AST/ASTContext.h"
#include "clang/Basic/TargetInfo.h"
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

namespace {
// Inventory walks file-scope declarations. Reject a contract written anywhere
// that inventory cannot represent, even in an otherwise unverified body.
bool designatesVerification(llvm::StringRef effect) {
  return effect == "crust.verified" || effect == "crust.return.interface";
}
struct ReturnPermission { bool shared; bool assumed; };
std::optional<ReturnPermission> returnPermission(const FunctionDecl *fn) {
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

std::string annotation(const Decl *d) {
  if (!d->hasAttrs())
    return "";
  auto attrs = d->getAttrs();
  if (attrs.size() == 1)
    if (auto *a = dyn_cast<AnnotateAttr>(attrs.front()))
      return a->getAnnotation().str();
  return "<unsupported attributes>";
}
bool handle(QualType t) {
  return !t.hasQualifiers() && t->isPointerType() &&
         !t->getPointeeType().hasQualifiers() &&
         t->getPointeeType()->isStructureType() && !t->isVariablyModifiedType();
}
// C adjusts array and function formals to pointer types. Their written
// declarators may carry preconditions or evaluation that a pointer CFG omits.
bool plainParameter(const ParmVarDecl *parameter) {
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
std::optional<BorrowedResult> borrowedResult(const FunctionDecl *fn, ASTContext &ctx) {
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
std::string trustDescription(const FunctionDecl *fn, llvm::StringRef effect, ASTContext &ctx) {
  auto text = fn->getNameAsString() + "=" + effect.str() + " " +
              fn->getType().getCanonicalType().getAsString(ctx.getPrintingPolicy());
  const auto result = borrowedResult(fn,ctx);
  if (result && result->explicitSource)
    text += " [result_from_arg=" + std::to_string(result->source) + "]";
  return text;
}
// Whole-object calls cannot inspect or replace a projected owner's pointer bits.
bool hasOwnedField(QualType t) {
  if (!handle(t)) return false;
  const auto *record = t->getPointeeType()->getAsRecordDecl()->getDefinition();
  if (!record) return false;
  for (const auto *field : record->fields())
    if (annotation(field) == "crust.own") return true;
  return false;
}
const Expr *operand(const Expr *e) {
  for (;;) {
    if (auto *paren = dyn_cast<ParenExpr>(e))
      e = paren->getSubExpr();
    else if (auto *cast = dyn_cast<ImplicitCastExpr>(e);
             cast && (cast->getCastKind() == CK_LValueToRValue ||
                      cast->getCastKind() == CK_FunctionToPointerDecay))
      e = cast->getSubExpr();
    else
      return e;
  }
}
const VarDecl *binding(const Expr *e) {
  auto *ref = dyn_cast<DeclRefExpr>(operand(e));
  return ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
}
// A checked identity provider contributes precisely the parameter expression
// substituted at a call. Checking the complete body prevents trusting a result
// annotation on an implementation that could return a different allocation.
enum class ReturnBody { Established, WrongSource, Unsupported };
ReturnBody checkReturnedSource(const FunctionDecl *fn, const BorrowedResult &result, ASTContext &ctx) {
  if (!fn->isFirstDecl() || fn->getMostRecentDecl() != fn ||
      fn->getStorageClass() != SC_Static || !fn->doesThisDeclarationHaveABody()) return ReturnBody::Unsupported;
  const auto *body = dyn_cast<CompoundStmt>(fn->getBody());
  if (!body || body->size() != 1) return ReturnBody::Unsupported;
  const auto *ret = dyn_cast<ReturnStmt>(*body->body_begin());
  if (!ret || !ret->getRetValue()) return ReturnBody::Unsupported;
  const auto *value = ret->getRetValue();
  const auto *param = dyn_cast_or_null<ParmVarDecl>(binding(value));
  if (!param || param->getDeclContext() != fn || !ctx.hasSameType(value->getType(),fn->getReturnType()))
    return ReturnBody::Unsupported;
  return param == fn->getParamDecl(result.source) ? ReturnBody::Established : ReturnBody::WrongSource;
}
llvm::json::Object resultContract(const BorrowedResult &result) {
  llvm::json::Array others;
  for (auto i : result.callBorrows) others.push_back(static_cast<int64_t>(i));
  return llvm::json::Object{{"source_parameter",static_cast<int64_t>(result.source)},
      {"source_selection",result.explicitSource ? "explicit" : "elided"},
      {"permission",result.shared ? "shared" : "exclusive"},
      {"call_scoped_shared_parameters",std::move(others)}};
}
// Resolve exactly one immutable file-scope dispatch slot. Reading this table
// cannot evaluate user expressions or observe a replacement callback in C11.
const FunctionDecl *deepCallback(const Expr *callee, ASTContext &ctx,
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
using Summaries = std::map<const FunctionDecl *, std::set<std::string>>;
struct Lower {
  ASTContext &ctx;
  const Summaries &summaries;
  const std::set<const FunctionDecl *> &returnDefinitions;
  Lower(ASTContext &context, const Summaries &verified, const std::set<const FunctionDecl *> &returns)
      : ctx(context), summaries(verified), returnDefinitions(returns) {}
  Program program{{}, {Block{}}};
  std::map<const VarDecl *, unsigned> slots;
  // Allocator capabilities are immutable inputs and have no owning operations.
  std::map<const VarDecl *, unsigned> allocators;
  bool addParameter(const FunctionDecl *f, const ParmVarDecl *p) {
    if (!plainParameter(p)) return false;
    if (ctx.hasSameType(p->getType(), ctx.IntTy) && !p->hasAttrs())
      return true;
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
  bool call(const CallExpr *c, const VarDecl *dest) {
    auto loc = c->getExprLoc();
    const auto *f = c->getDirectCallee();
    auto *ref = dyn_cast<DeclRefExpr>(operand(c->getCallee()));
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
          !handle(f->getParamDecl(0)->getType()) ||
          f->getParamDecl(0)->hasAttrs())
        return fail(loc, "unsupported contract signature");
      Op op;
      const VarDecl *arg = binding(c->getArg(0));
      if (effect == "crust.trust.destroy" ||
          effect == "crust.trust.arena.destroy") {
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
           kind != (effect == "crust.trust.destroy" ? Kind::Owner
                                                    : Kind::Region)) ||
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
    if (auto *b = dyn_cast<CompoundStmt>(s)) {
      for (auto *item : b->body()) {
        if (isa<DeclStmt>(item) && !outer)
          return fail(item->getBeginLoc(),
                      "owners require function-body scope");
        if (!stmt(item))
          return false;
      }
      return true;
    }
    if (auto *d = dyn_cast<DeclStmt>(s)) {
      auto *v =
          d->isSingleDecl() ? dyn_cast<VarDecl>(d->getSingleDecl()) : nullptr;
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
      if (!selected || selected->getCastKind() != CK_ToVoid || !zero || !zero->getValue().isZero() ||
          !slots.count(v) || program.slots[slots.at(v)].kind != Kind::Loan)
        return fail(loc, "end requires a tracked loan and an inert result");
      emit(Op::End, slots.at(v), 0, loc);
      return true;
    }
    if (auto *c = dyn_cast<CallExpr>(s))
      return call(c, nullptr);
    if (auto *b = dyn_cast<BinaryOperator>(s)) {
      if (b->getOpcode() == BO_Assign)
        if (const auto *member = dyn_cast<MemberExpr>(operand(b->getLHS())))
          return installField(member, moveSource(b->getRHS()), loc);
      auto *dest = binding(b->getLHS());
      if (b->getOpcode() == BO_Assign && slots.count(dest))
        return init(dest, b->getRHS());
    }
    if (auto *i = dyn_cast<IfStmt>(s)) {
      unsigned yes = fresh(), no = fresh(), join = fresh();
      auto &branch = program.blocks[current];
      branch.successors = {yes,no};
      if (!condition(i->getCond())) {
        const Expr *test = operand(i->getCond());
        bool negated = false;
        if (auto *neg = dyn_cast<UnaryOperator>(test); neg && neg->getOpcode()==UO_LNot) {
          test = neg->getSubExpr();
          negated = true;
        }
        const VarDecl *owner = binding(test);
        if (!slots.count(owner) || program.slots[slots.at(owner)].kind != Kind::Owner)
          return fail(loc, "condition requires an int parameter or owner presence test");
        branch.guard = Guard::Present;
        branch.slot = slots.at(owner);
        branch.line = line(i->getCond()->getExprLoc());
        if (negated) branch.successors = {no,yes};
      }
      current = yes;
      if (!stmt(i->getThen()))
        return false;
      program.blocks[current].successors = {join};
      current = no;
      if (i->getElse() && !stmt(i->getElse()))
        return false;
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

int main(int argc, char **argv) {
  const std::string command = argc > 1 ? argv[1] : "";
  bool database = argc == 5 && std::string(argv[2]) == "-p";
  if ((!database && argc != 3) ||
      (command != "check" && command != "dump-ir" && command != "coverage" && command != "contracts")) {
    llvm::errs() << "usage: crust {check|dump-ir|coverage|contracts} [-p directory] source.c\n";
    return 2;
  }
  std::string source = argv[argc - 1];
  // Use the trusted resource beside the running checker, never a path from the
  // analyzed TU. Database validation and AST creation share one byte snapshot.
  static int executableAnchor;
  const auto executable = llvm::sys::fs::getMainExecutable(argv[0], &executableAnchor);
  const auto headerPath = std::filesystem::path(executable).parent_path() / "crust.h";
  std::ifstream bundled(headerPath, std::ios::binary);
  std::string publicHeader(65537, '\0');
  bundled.read(publicHeader.data(), static_cast<std::streamsize>(publicHeader.size()));
  if (bundled.bad() || !bundled.eof() || bundled.gcount() <= 0 || bundled.gcount() > 65536) {
    llvm::errs() << "CR902: missing or unreadable bundled annotation header\n";
    return 2;
  }
  publicHeader.resize(static_cast<std::size_t>(bundled.gcount()));
  if (database) {
    if (auto why = crust::validateDatabase(argv[3], source, publicHeader)) {
      llvm::errs() << "CR903: " << *why << "\n";
      return 2;
    }
  }
  std::ifstream input(source, std::ios::binary);
  if (!input) {
    llvm::errs() << "CR902: cannot open source file\n";
    return 2;
  }
  constexpr std::size_t maxSourceBytes = 1024 * 1024;
  std::string code(maxSourceBytes + 1, '\0');
  input.read(code.data(), static_cast<std::streamsize>(code.size()));
  if (input.bad() ||
      static_cast<std::size_t>(input.gcount()) > maxSourceBytes) {
    llvm::errs() << "CR902: unreadable or oversized source file\n";
    return 2;
  }
  code.resize(static_cast<std::size_t>(input.gcount()));
  std::map<std::string,std::string> headers;
  std::string headerError;
  if (!collectHeaders(std::filesystem::path(source).parent_path(),code,headers,headerError,publicHeader)) {
    llvm::errs() << "CR901: " << headerError << "\n";
    return 2;
  }
  auto fs = llvm::makeIntrusiveRefCnt<llvm::vfs::InMemoryFileSystem>();
  fs->setCurrentWorkingDirectory("/");
  fs->addFile("/crust.h", 0,
              llvm::MemoryBuffer::getMemBufferCopy(publicHeader));
  llvm::json::Object headerDigests;
  for (const auto &[name,content] : headers) {
    fs->addFile("/" + name,0,llvm::MemoryBuffer::getMemBufferCopy(content));
    const auto digest = llvm::SHA256::hash(llvm::arrayRefFromStringRef(content));
    headerDigests[name] = llvm::toHex(digest,true);
  }
  auto ast = tooling::buildASTFromCodeWithArgs(
      code,
      {"-xc", "-std=c11", "-pedantic-errors", "-Werror", "-nostdinc", "-I/",
       "-DCRUST_ANALYSIS=1", "--no-default-config"},
      "/input.c", "clang", std::make_shared<PCHContainerOperations>(),
      tooling::getClangStripDependencyFileAdjuster(), {}, nullptr, fs);
  if (!ast || ast->getDiagnostics().hasErrorOccurred())
    return 2;
  auto &ctx = ast->getASTContext();
  ContractScope scope;
  if (!scope.TraverseDecl(ctx.getTranslationUnitDecl())) {
    llvm::errs() << "CR904: function contract requires file-scope function declaration\n";
    return 2;
  }
  llvm::json::Array report;
  std::set<std::string> declarations;
  bool good = true;
  Summaries summaries;
  std::set<const FunctionDecl *> returnDefinitions;
  llvm::json::Object verifiedReturns, borrowedReturns, verifiedBorrowedReturns;
  for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
    auto *f = dyn_cast<FunctionDecl>(decl);
    if (isa<FileScopeAsmDecl>(decl)) {
      llvm::errs() << "CR901: file-scope assembly is unsupported\n";
      return 2;
    }
    if (!f)
      continue;
    for (const auto *a : f->specific_attrs<AnnotateAttr>()) {
      if (a->getAnnotation().starts_with("crust.trust."))
        declarations.insert(trustDescription(f,a->getAnnotation(),ctx));
    }
    const auto mode = returnPermission(f);
    const auto result = borrowedResult(f,ctx);
    if (mode && mode->assumed && result) {
      auto data = resultContract(*result);
      data["assumption"] = "synchronous_nonnull_borrow_no_other_escape";
      borrowedReturns[f->getNameAsString()] = std::move(data);
    }
    bool designated = false;
    for (auto *d : f->redecls())
      for (auto *a : d->specific_attrs<AnnotateAttr>())
        designated |= designatesVerification(a->getAnnotation());
    if (!f->doesThisDeclarationHaveABody() &&
        (!designated || f->hasBody() || f != f->getMostRecentDecl()))
      continue;
    auto &manager = ctx.getSourceManager();
    const auto origin = manager.getExpansionLoc(f->getLocation());
    const std::string declarationFile = manager.isWrittenInMainFile(origin)
        ? source : (std::filesystem::path(source).parent_path() /
                    std::filesystem::path(manager.getFilename(origin).str()).filename()).string();
    llvm::json::Object row{{"function", f->getNameAsString()},
                           {"declaration_file", declarationFile},
                           {"status", "unverified"}};
    if (mode && !mode->assumed) {
      const auto bodyResult = result ? checkReturnedSource(f,*result,ctx) : ReturnBody::Unsupported;
      if (bodyResult == ReturnBody::Established) {
        auto data = resultContract(*result);
        data["evidence"] = "direct_return_of_bound_parameter";
        data["cfg_scope"] = "instantiated_at_verified_calls";
        row["borrowed_return"] = std::move(data);
        verifiedBorrowedReturns[f->getNameAsString()] = resultContract(*result);
        row["status"] = "verified";
        row["trust"] = llvm::json::Array{};
        returnDefinitions.insert(f);
      } else {
        good = false;
        row["status"] = bodyResult == ReturnBody::WrongSource ? "rejected" : "unsupported";
        row["code"] = bodyResult == ReturnBody::WrongSource ? "CR007" : "CR900";
        row["message"] = "borrowed provider requires a static direct return of its declared source";
        row["line"] = static_cast<int64_t>(manager.getExpansionLineNumber(f->getLocation()));
        row["trust"] = llvm::json::Array{};
      }
    } else if (designated) {
      Lower lower{ctx,summaries,returnDefinitions};
      const bool exportsInterface = annotation(f) == "crust.return.interface";
      if (exportsInterface) lower.exportingFunction = f;
      bool sig = designatesVerification(annotation(f)) && f->isFirstDecl() &&
                 f->getMostRecentDecl() == f &&
                 (exportsInterface ? handle(f->getReturnType()) : f->getReturnType()->isVoidType()) &&
                 f->getType()->getAs<FunctionProtoType>() && !f->isVariadic();
      for (auto *p : f->parameters())
        sig &= lower.addParameter(f,p);
      if (!f->hasBody())
        lower.fail(f->getLocation(), "designated function has no definition");
      else if (!sig || (exportsInterface && lower.allocators.size() > 1))
        lower.fail(f->getLocation(),
                   "unsupported verified signature or redeclaration");
      else if (lower.stmt(f->getBody(), true)) {
        if (exportsInterface && !lower.exportedField)
          lower.fail(f->getLocation(), "owning interface definition must specify an origin member");
        else lower.error = verify(lower.program);
      }
      llvm::json::Array trust;
      for (auto &t : lower.trust)
        trust.push_back(t);
      row["trust"] = std::move(trust);
      if (!lower.error.code.empty()) {
        good = false;
        row["status"] =
            lower.error.code.rfind("CR9", 0) == 0 ? "unsupported" : "rejected";
        row["code"] = lower.error.code;
        row["message"] = lower.error.message;
        row["line"] = lower.error.line;
      } else {
        if (exportsInterface) {
          row["return_contract"] = lower.interfaceSummary();
          verifiedReturns[f->getNameAsString()] = lower.interfaceSummary();
        }
        if (!exportsInterface && f->getStorageClass() == SC_Static && lower.allocators.empty())
          summaries.emplace(f, lower.trust);
        row["status"] =
            lower.trust.empty() ? "verified" : "verified_with_trust";
        if (std::string(argv[1]) == "dump-ir")
          row["ir"] = dump(lower.program);
      }
    }
    report.push_back(std::move(row));
  }
  if (command == "coverage" || command == "contracts") {
    llvm::json::Array contracts;
    for (const auto &declaration : declarations) contracts.push_back(declaration);
    llvm::json::Object inventory{
        {"translation_unit", source}, {"profile", "crust-c11-v2"},
        {"llvm", LLVM_VERSION_STRING}, {"target", ctx.getTargetInfo().getTriple().str()},
        {"annotation_header_sha256",llvm::toHex(llvm::SHA256::hash(llvm::arrayRefFromStringRef(publicHeader)),true)}, {"project_headers", std::move(headerDigests)}, {"database_checked", database}, {"trusted_declarations", std::move(contracts)}};
    inventory["verified_borrowed_returns"] = std::move(verifiedBorrowedReturns);
    inventory["trusted_borrowed_returns"] = std::move(borrowedReturns);
    inventory["verified_interface_returns"] = std::move(verifiedReturns);
    if (command == "coverage") inventory["functions"] = std::move(report);
    llvm::outs() << llvm::formatv("{0:2}\n", llvm::json::Value(std::move(inventory)));
  } else {
    llvm::outs() << llvm::formatv("{0:2}\n", llvm::json::Value(std::move(report)));
  }
  return good ? 0 : 1;
}
