// Admit one Clang extension only after proving the whole declaration is unused.
// Preprocessed identifier counts deliberately overapproximate semantic uses.
#pragma once
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/Basic/DiagnosticSema.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Lex/Preprocessor.h"
#include <map>
#include <set>
#include <vector>

namespace crust::admission {
class WideEnumerators : public clang::RecursiveASTVisitor<WideEnumerators> {
  clang::ASTContext &ctx;
  const unsigned intWidth;
  bool followDependencies;
  std::set<const clang::Decl *> visited;
  std::set<const clang::Type *> types;

  void inspectType(clang::QualType type) {
    if (!followDependencies || type.isNull() || !types.insert(type.getTypePtr()).second) return;
    TraverseType(type);
    const auto canonical = ctx.getCanonicalType(type);
    if (canonical != type) inspectType(canonical);
  }
public:
  std::vector<clang::SourceLocation> sites;
  WideEnumerators(clang::ASTContext &ctx, bool follow)
      : ctx(ctx), intWidth(ctx.getIntWidth(ctx.IntTy)), followDependencies(follow) {}

  bool TraverseDecl(clang::Decl *decl) {
    if (!decl || !visited.insert(decl).second) return true;
    return RecursiveASTVisitor::TraverseDecl(decl);
  }
  bool VisitExpr(clang::Expr *expr) { inspectType(expr->getType()); return true; }
  bool VisitValueDecl(clang::ValueDecl *decl) { inspectType(decl->getType()); return true; }
  bool VisitTagType(clang::TagType *type) {
    return !followDependencies || TraverseDecl(type->getDecl()->getDefinition());
  }
  bool VisitTypedefType(clang::TypedefType *type) {
    return !followDependencies || TraverseDecl(type->getDecl());
  }
  bool VisitDeclRefExpr(clang::DeclRefExpr *expr) {
    if (!followDependencies) return true;
    auto *decl = expr->getDecl();
    if (auto *item = clang::dyn_cast<clang::EnumConstantDecl>(decl))
      return TraverseDecl(clang::cast<clang::EnumDecl>(item->getDeclContext()));
    if (auto *function = clang::dyn_cast<clang::FunctionDecl>(decl))
      for (auto *other : function->redecls()) TraverseDecl(other);
    if (auto *var = clang::dyn_cast<clang::VarDecl>(decl))
      for (auto *other : var->redecls()) TraverseDecl(other);
    return TraverseDecl(decl);
  }
  bool VisitEnumConstantDecl(clang::EnumConstantDecl *item) {
    const auto &v = item->getInitVal();
    if (v.isNegative() ? v.getSignificantBits() > intWidth : v.getActiveBits() >= intWidth)
      sites.push_back(item->getLocation());
    return true;
  }
};

class UnusedEnums {
  bool enabled = false;
  bool strict = true;
  std::map<const clang::IdentifierInfo *, unsigned> identifiers;
  std::set<const clang::IdentifierInfo *> singleDeclarators;
  const clang::IdentifierInfo *afterBrace = nullptr;
  bool closingBrace = false;
public:
  void observe(clang::CompilerInstance &ci, bool retry) {
    using namespace clang;
    enabled = true;
    strict = !retry;
    // The semantic audit enumerates the actual AST values even if a source
    // pragma suppressed Clang's diagnostic. No other extension is remapped.
    if (retry) ci.getDiagnostics().setSeverity(diag::ext_c23_enum_value_not_int, diag::Severity::Ignored, {});
    ci.getPreprocessor().setTokenWatcher([this](const Token &token) {
      auto *id = token.is(tok::identifier) ? token.getIdentifierInfo() : nullptr;
      if (id) ++identifiers[id];
      if (afterBrace && token.is(tok::semi)) singleDeclarators.insert(afterBrace);
      afterBrace = closingBrace ? id : nullptr;
      closingBrace = token.is(tok::r_brace);
    });
  }

  bool check(clang::ASTContext &ctx, const std::set<std::string> &selected) const {
    using namespace clang;
    if (!enabled) return true;
    WideEnumerators wide(ctx, strict);
    if (strict) {
      // Preserve the compiler's ordinary strict TU policy. Independently
      // inspect selected dependencies even under source diagnostic pragmas.
      for (auto *d : ctx.getTranslationUnitDecl()->decls())
        if (auto *fn = dyn_cast<FunctionDecl>(d); fn && selected.count(fn->getNameAsString()))
          wide.TraverseDecl(fn);
    } else {
      wide.TraverseDecl(ctx.getTranslationUnitDecl());
    }
    if (wide.sites.empty()) return true;
    std::set<unsigned> safe;
    for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
      auto *e = dyn_cast<EnumDecl>(decl);
      if (!e || e->getIdentifier() || e->hasAttrs() || !e->isCompleteDefinition()) continue;
      auto *alias = e->getTypedefNameForAnonDecl();
      auto unique = [this](const NamedDecl *d) {
        auto it = identifiers.find(d->getIdentifier());
        return it != identifiers.end() && it->second == 1;
      };
      if (!alias || alias->hasAttrs() || !unique(alias) ||
          !singleDeclarators.count(alias->getIdentifier())) continue;
      bool unused = true;
      for (auto *item : e->enumerators())
        unused &= unique(item) && !item->hasAttrs();
      if (!unused) continue;
      for (auto *item : e->enumerators())
        safe.insert(item->getLocation().getRawEncoding());
    }
    for (auto loc : wide.sites) {
      if (!strict && safe.count(loc.getRawEncoding())) continue;
      auto &d = ctx.getDiagnostics();
      d.Report(loc, d.getCustomDiagID(DiagnosticsEngine::Error,
               "CR851: wide enumerator lacks an isolated unused file-scope typedef"));
      return false;
    }
    return true;
  }
};
}
