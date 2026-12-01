#pragma once
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"

namespace crust::source {
using namespace clang;
enum class ParameterEffect { Consume, ReturnShared, ReturnExclusive };
enum class Evidence { Definition, Assumed };

// The declaration and its formal are valid only in the owning ASTContext.
struct FunctionContract {
  const FunctionDecl *function;
  const ParmVarDecl *parameter;
  ParameterEffect effect;
  Evidence evidence;

  unsigned position() const { return parameter->getFunctionScopeIndex(); }
};
inline const Expr *operand(const Expr *e) {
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
inline const VarDecl *binding(const Expr *e) {
  auto *ref = dyn_cast<DeclRefExpr>(operand(e));
  return ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
}
// A checked identity provider contributes precisely the parameter expression
// substituted at a call. Checking the complete body prevents trusting a result
// annotation on an implementation that could return a different allocation.
enum class ReturnBody { Established, WrongSource, Unsupported };
inline ReturnBody checkReturnedSource(const FunctionContract &contract, ASTContext &ctx) {
  const auto *fn = contract.function;
  if (contract.evidence != Evidence::Definition || contract.effect == ParameterEffect::Consume ||
      contract.parameter->getDeclContext() != fn) return ReturnBody::Unsupported;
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
  return param == contract.parameter ? ReturnBody::Established : ReturnBody::WrongSource;
}
} // namespace crust::source
