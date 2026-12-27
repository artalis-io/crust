#include "components.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/SourceManager.h"
#include <sstream>

namespace crust::components {
using namespace clang;

// Natural complete structs only. Unselected members retain their configured
// footprint. No source operation can observe them in this subset.
static std::string packet(const Contract &b, unsigned bytes, unsigned align, unsigned i, unsigned off) {
  std::ostringstream s;
  s << "loan1 " << b.mode << ' ' << b.type << ' ' << bytes << ' ' << align << ' '
    << i << ' ' << off << ' ' << b.fallback << "\nborrow 0 1 "
    << (b.reads() ? "read nz reread else checked_int" : "skip") << " finish 1 frame 0\n";
  return s.str();
}

std::string lower(ASTContext &ctx, const Contract &b) {
  if (b.grows()) return lowerGrowth(ctx,b);
  const FunctionDecl *fn = nullptr;
  for (auto *d : ctx.getTranslationUnitDecl()->decls())
    if (auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == b.function && f->doesThisDeclarationHaveABody()) {
      if (fn) return {};
      fn = f;
    }
  if (!fn || !ctx.getSourceManager().isWrittenInMainFile(fn->getLocation()) ||
      fn->getStorageClass()!=SC_Static || fn->hasAttrs() || fn->getNumParams()!=1 || fn->isVariadic() ||
      !fn->getType()->isFunctionProtoType() || ctx.getCharWidth()!=8) return {};
  auto *arg = fn->getParamDecl(0);
  auto t = arg->getOriginalType();
  if (arg->hasAttrs() || !t->isPointerType() || t.hasQualifiers()) return {};
  auto obj = t->getPointeeType();
  auto *r = obj->getAsRecordDecl();
  if (obj.getCVRQualifiers() != (b.mode=="shared" ? unsigned(Qualifiers::Const) : 0u) ||
      !r || !(r=r->getDefinition()) || !r->isStruct() || r->getName()!=b.record ||
      r->hasAttrs() || r->hasFlexibleArrayMember() || ctx.getTypeSize(obj)>65536*8) return {};
  for (auto *f : r->fields())
    if (f->isBitField() || f->hasAttrs() || !f->getIdentifier()) return {};
  auto *body = dyn_cast<CompoundStmt>(fn->getBody());
  if (!body) return {};
  unsigned index=0, offset=0;
  if (!b.reads()) {
    if (!fn->getReturnType()->isVoidType() || !body->body_empty()) return {};
  } else {
    QualType value = b.type=="i32" ? ctx.IntTy : ctx.getSizeType();
    if (ctx.getTypeSize(ctx.IntTy)!=32 || !ctx.hasSameType(ctx.getSizeType(),ctx.UnsignedLongTy) ||
        ctx.getTypeSize(ctx.UnsignedLongTy)!=64 || !ctx.hasSameType(fn->getReturnType(),value) ||
        body->size()!=1) return {};
    auto *ret=dyn_cast<ReturnStmt>(*body->body_begin());
    auto *choice=ret ? dyn_cast_or_null<ConditionalOperator>(ret->getRetValue()) : nullptr;
    if (!choice || !ctx.hasSameType(choice->getType(),value)) return {};
    auto load = [&](const Expr *x) -> const FieldDecl * {
      auto *c=dyn_cast<ImplicitCastExpr>(x);
      if (!c || c->getCastKind()!=CK_LValueToRValue || !ctx.hasSameType(c->getType(),value)) return nullptr;
      auto *m=dyn_cast<MemberExpr>(c->getSubExpr());
      if (!m || !m->isArrow()) return nullptr;
      auto *field=dyn_cast<FieldDecl>(m->getMemberDecl());
      auto *base=dyn_cast<ImplicitCastExpr>(m->getBase());
      if (!base || base->getCastKind()!=CK_LValueToRValue) return nullptr;
      auto *ref=dyn_cast<DeclRefExpr>(base->getSubExpr());
      return ref && ref->getDecl()==arg && field && field->getParent()==r &&
        field->getName()==b.member && ctx.hasSameType(field->getType(),value) ? field : nullptr;
    };
    auto *field=load(choice->getCond());
    if (!field || load(choice->getTrueExpr())!=field) return {};
    index=field->getFieldIndex();
    offset=ctx.getFieldOffset(field)/8;
    const auto *other=choice->getFalseExpr();
    if (b.type=="u64") {
      auto *cast=dyn_cast<ImplicitCastExpr>(other);
      if (!cast || cast->getCastKind()!=CK_IntegralCast || !ctx.hasSameType(cast->getType(),value)) return {};
      other=cast->getSubExpr();
    }
    other=other->IgnoreParens();
    auto constant = [&](const Expr *x) -> std::optional<uint64_t> {
      auto *lit=dyn_cast<IntegerLiteral>(x);
      if (!lit || !ctx.hasSameType(lit->getType(),ctx.IntTy) || lit->getValue().getActiveBits()>31)
        return std::nullopt;
      return lit->getValue().getZExtValue();
    };
    auto result=constant(other);
    if (auto *mul=dyn_cast<BinaryOperator>(other)) {
      auto lhs=constant(mul->getLHS()), rhs=constant(mul->getRHS());
      if (!lhs || !rhs || mul->getOpcode()!=BO_Mul || !ctx.hasSameType(mul->getType(),ctx.IntTy)) return {};
      result=*lhs * *rhs;
    }
    if (!result || *result!=b.fallback) return {};
  }
  return packet(b,ctx.getTypeSize(obj)/8,ctx.getTypeAlign(obj)/8,index,offset);
}

bool corresponds(ASTContext &ctx, const Contract &b, const std::string &wire) {
  if (b.grows()) return matchGrowth(ctx,b,wire);
  unsigned definitions=0;
  for (const auto *d : ctx.getTranslationUnitDecl()->decls()) {
    const auto *f=dyn_cast<FunctionDecl>(d);
    if (!f || f->getName()!=b.function || !f->doesThisDeclarationHaveABody()) continue;
    if (++definitions!=1 || !ctx.getSourceManager().isWrittenInMainFile(f->getLocation()) ||
        f->hasAttrs() || f->getStorageClass()!=SC_Static || !f->getType()->isFunctionProtoType() ||
        f->isVariadic() || f->param_size()!=1 || ctx.getCharWidth()!=8) return false;
    const auto *p=f->getParamDecl(0);
    const auto ptr=p->getOriginalType().getCanonicalType();
    if (p->hasAttrs() || ptr.hasQualifiers() || !ptr->isPointerType()) return false;
    const auto qt=ptr->getPointeeType();
    const auto *rd=qt->getAsRecordDecl();
    if (!rd || !(rd=rd->getDefinition()) || rd->hasAttrs() || !rd->isStruct() ||
        rd->getName()!=b.record || rd->hasFlexibleArrayMember() || qt.isVolatileQualified() ||
        qt.isRestrictQualified() || qt.isConstQualified()!=(b.mode=="shared")) return false;
    const auto &layout=ctx.getASTRecordLayout(rd);
    if (layout.getSize().getQuantity()>65536) return false;
    for (auto *m : rd->fields())
      if (m->hasAttrs() || !m->getIdentifier() || m->isBitField()) return false;
    const auto *body=dyn_cast<CompoundStmt>(f->getBody());
    if (!body) return false;
    unsigned ordinal=0, position=0;
    if (!b.reads()) {
      if (body->size()!=0 || !f->getReturnType()->isVoidType()) return false;
    } else {
      // Derive the projection from the declaration, then check every use
      // against it. Independently evaluate the restricted constant subtree.
      auto wanted=b.type=="i32" ? ctx.IntTy : ctx.UnsignedLongTy;
      if (body->size()!=1 || ctx.getTypeSize(ctx.IntTy)!=32 || ctx.getTypeSize(ctx.UnsignedLongTy)!=64 ||
          !ctx.hasSameType(ctx.getSizeType(),ctx.UnsignedLongTy) ||
          !ctx.hasSameType(f->getReturnType(),wanted)) return false;
      const FieldDecl *target=nullptr;
      for (auto *item : rd->fields())
        if (item->getName()==b.member) target=item;
      if (!target || !ctx.hasSameType(target->getType(),wanted)) return false;
      ordinal=target->getFieldIndex();
      position=layout.getFieldOffset(ordinal)/8;
      auto *exit=dyn_cast<ReturnStmt>(*body->body_begin());
      auto *sel=exit ? dyn_cast_or_null<ConditionalOperator>(exit->getRetValue()) : nullptr;
      if (!sel || !ctx.hasSameType(sel->getType(),wanted)) return false;
      for (const Expr *x : {sel->getCond(),sel->getTrueExpr()}) {
        auto *v=dyn_cast<ImplicitCastExpr>(x);
        if (!v || !ctx.hasSameType(v->getType(),wanted) || v->getCastKind()!=CK_LValueToRValue) return false;
        auto *access=dyn_cast<MemberExpr>(v->getSubExpr());
        if (!access || !access->isArrow() || access->getMemberDecl()!=target) return false;
        auto *cast=dyn_cast<ImplicitCastExpr>(access->getBase());
        if (!cast || cast->getCastKind()!=CK_LValueToRValue) return false;
        auto *id=dyn_cast<DeclRefExpr>(cast->getSubExpr());
        if (!id || id->getDecl()!=p) return false;
      }
      const Expr *rhs=sel->getFalseExpr();
      if (b.type=="u64") {
        auto *toSize=dyn_cast<ImplicitCastExpr>(rhs);
        if (!toSize || toSize->getCastKind()!=CK_IntegralCast ||
            !ctx.hasSameType(toSize->getType(),wanted)) return false;
        rhs=toSize->getSubExpr();
      }
      rhs=rhs->IgnoreParens();
      if (!ctx.hasSameType(rhs->getType(),ctx.IntTy)) return false;
      if (auto *op=dyn_cast<BinaryOperator>(rhs)) {
        if (op->getOpcode()!=BO_Mul) return false;
        for (auto *operand : {op->getLHS(),op->getRHS()})
          if (!isa<IntegerLiteral>(operand) || !ctx.hasSameType(operand->getType(),ctx.IntTy)) return false;
      } else if (!isa<IntegerLiteral>(rhs)) return false;
      if (!rhs->isIntegerConstantExpr(ctx)) return false;
      auto n=rhs->EvaluateKnownConstInt(ctx);
      if (n.isNegative() || n.getZExtValue()!=b.fallback) return false;
    }
    if (packet(b,layout.getSize().getQuantity(),layout.getAlignment().getQuantity(),ordinal,position)!=wire)
      return false;
  }
  return definitions==1;
}
}
