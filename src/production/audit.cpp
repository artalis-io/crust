// Runs alongside Clang's JSON dumper in the same CompilerInstance.
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Lex/PPCallbacks.h"
#include "clang/Lex/Preprocessor.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <set>

namespace {
using namespace clang;

class Syntax : public RecursiveASTVisitor<Syntax> {
public:
  explicit Syntax(ASTContext &ctx) : ctx(ctx) {}
  bool VisitParmVarDecl(ParmVarDecl *param) {
    auto type = param->getOriginalType();
    return !type->isArrayType() && !type->isFunctionType() && !type->isVariablyModifiedType();
  }
  bool VisitTypeLoc(TypeLoc loc) {
    if (loc.getType()->isVariablyModifiedType()) return false;
    // JSON may omit effects embedded in declarators or type expressions.
    switch (loc.getTypeLocClass()) {
    case TypeLoc::Builtin: case TypeLoc::Record: case TypeLoc::Typedef:
    case TypeLoc::Pointer: case TypeLoc::Qualified: case TypeLoc::FunctionProto:
    case TypeLoc::Paren: return true;
    default: return false;
    }
  }
  bool VisitCastExpr(CastExpr *expr) {
    // A cast to an object pointer can impose an alignment precondition even
    // before dereference. Ask Clang for the effective alignment, including
    // typedefs, record attributes and alignment inherited from members.
    if (expr->getCastKind() != CK_BitCast) return true;
    auto object = expr->getType()->getPointeeType();
    if (object.isNull() || !object->isObjectType() || object->isIncompleteType()) return true;
    // These are standard scalar types, so their maximum is a conservative
    // lower bound on malloc's required fundamental alignment. The target's
    // maximum SIMD alignment can exceed that guarantee.
    const unsigned supported = std::max({ctx.getTypeAlign(ctx.VoidPtrTy),
                                         ctx.getTypeAlign(ctx.LongLongTy),
                                         ctx.getTypeAlign(ctx.LongDoubleTy)});
    return ctx.getTypeAlign(object) <= supported;
  }
  bool VisitDecl(Decl *decl) {
    return !decl->hasAttrs();
  }
  // Decode only value-preserving wrappers that the ownership frontend admits.
  // A reference to an arbitrary local does not imply enclosing recovery.
  const Expr *value(const Expr *expr) const {
    while (true) {
      expr = expr->IgnoreParens();
      const auto *cast = dyn_cast<ImplicitCastExpr>(expr);
      if (!cast) return expr;
      switch (cast->getCastKind()) {
      case CK_LValueToRValue: case CK_NoOp: case CK_FunctionToPointerDecay:
        break;
      case CK_BitCast:
        if (!cast->getType()->isVoidPointerType() ||
            !cast->getSubExpr()->getType()->isPointerType()) return expr;
        break;
      default: return expr;
      }
      expr = cast->getSubExpr();
    }
  }

  llvm::json::Object operand(const Expr *expr) const {
    expr = value(expr);
    if (const auto *size = dyn_cast<UnaryExprOrTypeTraitExpr>(expr)) {
      if (size->getKind() == UETT_SizeOf && size->isArgumentType())
        return llvm::json::Object{{"kind","sizeof"},{"type",size->getArgumentType().getAsString()}};
    }
    const auto *field = dyn_cast<MemberExpr>(expr);
    if (field && field->isArrow()) expr = value(field->getBase());
    const auto *ref = dyn_cast<DeclRefExpr>(expr);
    const auto *local = ref ? dyn_cast<VarDecl>(ref->getDecl()) : nullptr;
    if (!local || !local->isLocalVarDecl() || !local->hasInit()) return llvm::json::Object{{"kind","other"}};
    const auto *recovery = dyn_cast<CStyleCastExpr>(value(local->getInit()));
    if (!recovery || recovery->getCastKind() != CK_BitCast) return llvm::json::Object{{"kind","other"}};
    const auto *src = dyn_cast<DeclRefExpr>(value(recovery->getSubExpr()));
    const auto *param = src ? dyn_cast<ParmVarDecl>(src->getDecl()) : nullptr;
    if (!param || param->getFunctionScopeIndex() != 0 || param->getDeclContext() != local->getDeclContext())
      return llvm::json::Object{{"kind","other"}};
    if (field) return llvm::json::Object{{"kind","field"},{"name",field->getMemberDecl()->getNameAsString()}};
    return llvm::json::Object{{"kind","parent"}};
  }

  bool VisitCallExpr(CallExpr *call) {
    const auto *target = call->getDirectCallee();
    if (!target || call->getNumArgs() != 3) return true;
    auto &sm = ctx.getSourceManager();
    auto loc = sm.getExpansionLoc(call->getBeginLoc());
    if (!loc.isFileID()) return false;
    llvm::json::Array args;
    for (const auto *arg : call->arguments()) args.push_back(operand(arg));
    callOperands.push_back(llvm::json::Object{{"offset",sm.getFileOffset(loc)},
        {"id","0x" + llvm::utohexstr(reinterpret_cast<uintptr_t>(call),true)},
        {"target",target->getNameAsString()},{"args",std::move(args)}});
    return true;
  }
  llvm::json::Array callOperands;
  bool VisitStmt(Stmt *stmt) {
    if (!(isa<CallExpr, BinaryOperator, UnaryOperator, MemberExpr, ReturnStmt, IfStmt>(stmt)))
      return true;
    auto &sm = ctx.getSourceManager();
    auto loc = sm.getExpansionLoc(stmt->getBeginLoc());
    if (!loc.isFileID()) return false;
    events.push_back(std::string(stmt->getStmtClassName()) + "@" +
                     std::to_string(sm.getFileOffset(loc)));
    return true;
  }
  llvm::json::Array events;
private:
  ASTContext &ctx;
};

struct Probes : PPCallbacks {
  llvm::json::Array &log;
  DiagnosticsEngine &diags;
  Probes(llvm::json::Array &log, DiagnosticsEngine &diags) : log(log), diags(diags) {}
  void HasInclude(SourceLocation, llvm::StringRef name, bool angled, OptionalFileEntryRef entry,
                  SrcMgr::CharacteristicKind) override {
    log.push_back(llvm::json::Object{{"header",name.str()},{"angled",angled},{"found",bool(entry)}});
  }
  void MacroExpands(const Token &tok, const MacroDefinition &, SourceRange range,
                    const MacroArgs *) override {
    auto *identifier = tok.getIdentifierInfo();
    if (!identifier) return;
    auto name = identifier->getName();
    if (name == "__TIME__" || name == "__DATE__" || name == "__TIMESTAMP__")
      diags.Report(range.getBegin(),diags.getCustomDiagID(DiagnosticsEngine::Error,
          "CR852: time-dependent preprocessing is unsupported"));
  }
};

class Audit : public ASTConsumer {
public:
  Audit(std::string path, std::set<std::string> selected, CompilerInstance &ci)
      : path(std::move(path)), selected(std::move(selected)) {
    ci.getPreprocessor().addPPCallbacks(std::make_unique<Probes>(probes,ci.getDiagnostics()));
  }
  void HandleTranslationUnit(ASTContext &ctx) override {
    auto &diags = ctx.getDiagnostics();
    unsigned id = diags.getCustomDiagID(DiagnosticsEngine::Error,
        "CR851: unsupported declaration effects in audited production TU");
    llvm::json::Object report, operands;
    for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
      if (isa<FileScopeAsmDecl>(decl) || decl->hasAttr<AliasAttr>() || decl->hasAttr<IFuncAttr>()) {
        diags.Report(decl->getLocation(),id);
        return;
      }
      auto *fn = dyn_cast<FunctionDecl>(decl);
      if (!fn || !selected.count(fn->getNameAsString())) continue;
      Syntax audit(ctx);
      if (!audit.TraverseDecl(fn)) {
        diags.Report(fn->getLocation(),id);
        return;
      }
      if (fn->doesThisDeclarationHaveABody()) {
        report[fn->getNameAsString()] = std::move(audit.events);
        operands[fn->getNameAsString()] = std::move(audit.callOperands);
      }
    }
    std::error_code ec;
    llvm::raw_fd_ostream out(path,ec);
    if (ec) { diags.Report(id); return; }
    out << llvm::json::Value(llvm::json::Object{{"events",std::move(report)},{"call_operands",std::move(operands)},{"include_probes",std::move(probes)}});

  }
private:
  llvm::json::Array probes;
  std::string path;
  std::set<std::string> selected;
};

class Action : public PluginASTAction {
  bool ParseArgs(const CompilerInstance &, const std::vector<std::string> &args) override {
    if (args.size() < 2) return false;
    path=args.front();
    selected.insert(args.begin()+1,args.end());
    return true;
  }
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &ci, llvm::StringRef) override {
    return std::make_unique<Audit>(path,selected,ci);
  }
  std::string path;
  std::set<std::string> selected;
};
FrontendPluginRegistry::Add<Action> registration("crust-production-audit","audit production declarators and AST events");
}
