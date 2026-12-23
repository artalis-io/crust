#include "l0.hpp"
#include "../kernel/kernel.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include <algorithm>
#include <sstream>

namespace crust::l0 {
using namespace clang;

// The wire is intentionally closed. The selected function is bound separately
// by the source receipt. Only the two input positions and one local exist.
std::string lower(ASTContext &ctx, const std::string &name, const std::string &contract) {
  const FunctionDecl *fn = nullptr;
  for (auto *d : ctx.getTranslationUnitDecl()->decls())
    if (const auto *f = dyn_cast<FunctionDecl>(d); f && f->getName() == name && f->doesThisDeclarationHaveABody()) {
      if (fn) return {};
      fn = f;
    }
  if (!fn || !ctx.getSourceManager().isWrittenInMainFile(fn->getLocation()) ||
      fn->getStorageClass() != SC_Static || fn->hasAttrs() || fn->isVariadic() || fn->getNumParams() != 2 ||
      !ctx.hasSameType(ctx.getSizeType(),ctx.UnsignedLongTy) || ctx.getTypeSize(ctx.UnsignedLongTy) != 64 ||
      ctx.getTypeSize(ctx.IntTy) != 32 || ctx.getCharWidth() != 8) return {};
  auto size = [&](QualType t) { return ctx.hasSameType(t,ctx.getSizeType()); };
  const auto *cur = fn->getParamDecl(0), *need = fn->getParamDecl(1);
  const auto *body = dyn_cast<CompoundStmt>(fn->getBody());
  if (!body || body->size() != 3 || !size(fn->getReturnType()) || !size(cur->getType()) ||
      !size(need->getType()) || cur->hasAttrs() || need->hasAttrs()) return {};
  auto stmt = body->body_begin();
  const auto *decl = dyn_cast<DeclStmt>(*stmt++);
  const auto *loop = dyn_cast<WhileStmt>(*stmt++);
  const auto *exit = dyn_cast<ReturnStmt>(*stmt);
  if (!decl || !decl->isSingleDecl() || !loop || !exit || !exit->getRetValue()) return {};
  const auto *local = dyn_cast<VarDecl>(decl->getSingleDecl());
  if (!local || !local->hasInit() || !size(local->getType()) || local->hasAttrs() ||
      local->getStorageClass() != SC_None) return {};
  auto direct = [&](const Expr *x, const VarDecl *v) {
    auto *ref = dyn_cast<DeclRefExpr>(x);
    return ref && ref->getDecl() == v && size(ref->getType());
  };
  auto read = [&](const Expr *x, const VarDecl *v) {
    auto *c = dyn_cast<ImplicitCastExpr>(x);
    return c && c->getCastKind() == CK_LValueToRValue && size(c->getType()) && direct(c->getSubExpr(),v);
  };
  auto constant = [&](const Expr *x, unsigned value) {
    auto *c = dyn_cast<ImplicitCastExpr>(x);
    if (!c || c->getCastKind() != CK_IntegralCast || !size(c->getType())) return false;
    auto *lit = dyn_cast<IntegerLiteral>(c->getSubExpr());
    return lit && ctx.hasSameType(lit->getType(),ctx.IntTy) && lit->getValue() == value;
  };
  const auto *init = dyn_cast<ConditionalOperator>(local->getInit());
  const auto *cond = dyn_cast<BinaryOperator>(loop->getCond());
  const auto *mul = dyn_cast<CompoundAssignOperator>(loop->getBody());
  if (!init || !size(init->getType()) || !read(init->getCond(),cur) || !read(init->getTrueExpr(),cur) ||
      !constant(init->getFalseExpr(),16384) || !cond || cond->getOpcode() != BO_LT ||
      !read(cond->getLHS(),local) || !read(cond->getRHS(),need) || !mul || mul->getOpcode() != BO_MulAssign ||
      !direct(mul->getLHS(),local) || !constant(mul->getRHS(),2) || !size(mul->getComputationLHSType()) ||
      !size(mul->getComputationResultType()) || !read(exit->getRetValue(),local)) return {};
  return contract +
      "init 2 select 0 0 16384\n"
      "head 0 local 2 symbol 0 frame 3 symbol 1 facts 4 fresh 5\n"
      "0 ult 2 3 then 1 else 2\n"
      "1 checked_mul 2 2 to 5 definition 0\n"
      "cut 1 0 carry 5 to 0 forget 0 5 preserve 1\n"
      "2 return local 2\n";
}

// Independent second parse. Require the exact expanded expression tree as well
// as the declaration and computation types. No branching inside the body,
// shadow declarations, alternative entry, jumps, macros adding side effects,
// or extra returns. Integer values come from the expansion, never the spelling.
bool corresponds(ASTContext &ctx, const std::string &name, const std::string &wire) {
  const auto &sm = ctx.getSourceManager();
  unsigned matched = 0;
  for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
    auto *f = dyn_cast<FunctionDecl>(d);
    if (!f || f->getName() != name || !f->doesThisDeclarationHaveABody()) continue;
    if (++matched != 1 || !sm.isWrittenInMainFile(f->getLocation()) || f->getNumParams() != 2 ||
        f->hasAttrs() || f->isVariadic() || f->getStorageClass() != SC_Static ||
        ctx.getTypeSize(ctx.UnsignedLongTy) != 64 || ctx.getTypeSize(ctx.IntTy) != 32 ||
        !ctx.hasSameType(ctx.getSizeType(),ctx.UnsignedLongTy)) return false;
    const auto *block = dyn_cast<CompoundStmt>(f->getBody());
    if (!block || block->size() != 3) return false;
    auto it = block->body_begin();
    const auto *ds = dyn_cast<DeclStmt>(*it++);
    const auto *w = dyn_cast<WhileStmt>(*it++);
    const auto *r = dyn_cast<ReturnStmt>(*it);
    if (!ds || !ds->isSingleDecl() || !w || !r || !r->getRetValue()) return false;
    const auto *v = dyn_cast<VarDecl>(ds->getSingleDecl());
    const auto *x = f->getParamDecl(0), *y = f->getParamDecl(1);
    auto word = [&](QualType t) { return ctx.hasSameType(t,ctx.UnsignedLongTy); };
    if (!v || !v->hasInit() || v->getStorageClass() != SC_None || v->hasAttrs() || x->hasAttrs() || y->hasAttrs() ||
        x->getName() != "cur" || y->getName() != "need" || v->getName() != "ncap" ||
        !word(x->getType()) || !word(y->getType()) || !word(v->getType()) || !word(f->getReturnType())) return false;
    auto use = [&](const Expr *e, const ValueDecl *expected, bool load = true) {
      if (!word(e->getType())) return false;
      if (load) {
        const auto *c = dyn_cast<ImplicitCastExpr>(e);
        if (!c || c->getCastKind() != CK_LValueToRValue) return false;
        e = c->getSubExpr();
      }
      const auto *ref = dyn_cast<DeclRefExpr>(e);
      return ref && ref->getDecl() == expected;
    };
    auto literal = [&](const Expr *e, unsigned n) {
      auto *a = dyn_cast<ImplicitCastExpr>(e);
      if (!a || !word(a->getType()) || a->getCastKind() != CK_IntegralCast) return false;
      const auto *b = dyn_cast<IntegerLiteral>(a->getSubExpr());
      return b && b->getValue() == n && ctx.hasSameType(b->getType(),ctx.IntTy);
    };
    auto *sel = dyn_cast<ConditionalOperator>(v->getInit());
    auto *cmp = dyn_cast<BinaryOperator>(w->getCond());
    auto *assign = dyn_cast<CompoundAssignOperator>(w->getBody());
    if (!sel || !use(sel->getCond(),x) || !use(sel->getTrueExpr(),x) || !literal(sel->getFalseExpr(),16384) ||
        !cmp || cmp->getOpcode() != BO_LT || !use(cmp->getLHS(),v) || !use(cmp->getRHS(),y) ||
        !assign || assign->getOpcode() != BO_MulAssign || !use(assign->getLHS(),v,false) ||
        !word(assign->getComputationLHSType()) || !word(assign->getComputationResultType()) ||
        !literal(assign->getRHS(),2) || !use(r->getRetValue(),v)) return false;
  }
  return matched == 1 && wire ==
      "l0 1 size_t u64 rank4 cur need\nrequires need <= 9223372036854775807\n"
      "invariant 0 ncap >= 0\nensures result >= need nowrap\n"
      "init 2 select 0 0 16384\nhead 0 local 2 symbol 0 frame 3 symbol 1 facts 4 fresh 5\n"
      "0 ult 2 3 then 1 else 2\n1 checked_mul 2 2 to 5 definition 0\n"
      "cut 1 0 carry 5 to 0 forget 0 5 preserve 1\n2 return local 2\n";
}

// Native specialization of L0Accept.search. The kernel arithmetic entry point
// uses the same bounded substitution and elimination attempts as pathEntails.
using Row = std::array<__int128_t,7>;
using Rows = std::vector<Row>;
static bool entails(const Rows &context, const Row &goal) {
  std::ostringstream text;
  auto emit = [&](const Row &r) {
    for (auto v : r) {
      if (v < 0) { text << '-'; v = -v; }
      text << static_cast<uint64_t>(v) << ' ';
    }
    text << '\n';
  };
  emit(goal);
  for (const auto &row : context) emit(row);
  std::istringstream input(text.str());
  const auto answer = entailsProbe(input);
  return answer == "primary" || answer == "fallback";
}

bool check(const std::string &wire) {
  // A single canonical decoding. No partial parse or ignored metadata.
  std::istringstream stream(wire);
  auto line = [&](const char *expected) {
    std::string s;
    return std::getline(stream,s) && !stream.eof() && s == expected;
  };
  if (!line("l0 1 size_t u64 rank4 cur need") || !line("requires need <= 9223372036854775807") ||
      !line("invariant 0 ncap >= 0") || !line("ensures result >= need nowrap") ||
      !line("init 2 select 0 0 16384") ||
      !line("head 0 local 2 symbol 0 frame 3 symbol 1 facts 4 fresh 5") ||
      !line("0 ult 2 3 then 1 else 2") || !line("1 checked_mul 2 2 to 5 definition 0") ||
      !line("cut 1 0 carry 5 to 0 forget 0 5 preserve 1") ||
      !line("2 return local 2") || stream.peek() != EOF) return false;

  constexpr __int128_t max = static_cast<__int128_t>(UINT64_MAX);
  const Row bound{-INT64_MAX,0,1}, invariant{0,-1}, taken{1,1,-1}, leave{0,-1,1};
  const Rows ranges{invariant,Row{-max,1},Row{0,0,-1},Row{-max,0,1}};
  auto context = [&](Rows facts) {
    facts.insert(facts.end(),ranges.begin(),ranges.end());
    return facts;
  };
  const auto head = context({bound});
  if (!entails(head,invariant)) return false;

  // The two refinements cover all unsigned comparisons. The exit reads
  // local 2 before any multiplication, including zero iterations.
  if (!entails(context({bound,leave}),leave)) return false;
  auto body = context({bound,taken});
  if (!entails(body,Row{-max,2})) return false;

  // Slot 5 starts vacant. Its fresh product is tied to both directions
  // of the equation. Check every re-entry row against the full context
  // before projection. Only the need bound survives in the facts slot.
  Rows facts{bound,taken,Row{0,-2,0,0,0,0,1},Row{0,2,0,0,0,0,-1}};
  Rows back = context(facts);
  back.push_back(Row{0,0,0,0,0,0,-1});
  back.push_back(Row{-max,0,0,0,0,0,1});
  auto lifted = [](Row r) { r[6] = r[1]; r[1] = 0; return r; };
  for (const auto &r : head)
    if (!entails(back,lifted(r))) return false;
  if (!entails(back,lifted(invariant))) return false;
  facts.erase(std::remove_if(facts.begin(),facts.end(),
      [](const Row &r) { return r[1] || r[6]; }),facts.end());
  return facts == Rows{bound};
}
} // namespace crust::l0
