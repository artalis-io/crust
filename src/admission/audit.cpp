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

#ifdef CRUST_EXTRA_OPERANDS
#include CRUST_EXTRA_OPERANDS
#else
struct ExtraOperands {
  llvm::json::Array callOperands;
  llvm::json::Object windowOps;
  bool observe(const CallExpr *, ASTContext &) { return true; }
  void observe(const BinaryOperator *) {}
};
#endif

class Syntax : public RecursiveASTVisitor<Syntax> {
public:
  explicit Syntax(ASTContext &ctx, bool literalArrays, bool layout, bool resources)
      : ctx(ctx), literalArrays(literalArrays), captureLayout(layout), resourceOperands(resources) {}
  bool VisitParmVarDecl(ParmVarDecl *param) {
    auto type = param->getOriginalType();
    return !type->isArrayType() && !type->isFunctionType() && !type->isVariablyModifiedType();
  }
  bool VisitTypeLoc(TypeLoc loc) {
    if (loc.getType()->isVariablyModifiedType()) return false;
    // JSON may omit effects embedded in declarators or type expressions.
    switch (loc.getTypeLocClass()) {
    case TypeLoc::ConstantArray: {
      const Expr *bound = loc.castAs<ConstantArrayTypeLoc>().getSizeExpr();
      if (!literalArrays || !bound || !isa<IntegerLiteral>(bound)) return false;
      literalBounds.insert(bound);
      return true;
    }
    case TypeLoc::Builtin: case TypeLoc::Record: case TypeLoc::Typedef:
    case TypeLoc::Pointer: case TypeLoc::Qualified: case TypeLoc::FunctionProto:
    case TypeLoc::Paren: return true;
    default: return false;
    }
  }
  bool VisitCastExpr(CastExpr *expr) {
    if (captureLayout && expr->getCastKind() == CK_BitCast) {
      auto definition = [](QualType type) -> const RecordDecl * {
        if (!type->isPointerType()) return nullptr;
        const auto *record = type->getPointeeType()->getAsRecordDecl();
        return record ? record->getDefinition() : nullptr;
      };
      const auto *from = definition(expr->getSubExpr()->getType());
      const auto *to = definition(expr->getType());
      if (from && to)
        layouts[nodeId(expr)] = llvm::json::Object{{"from", nodeId(from)}, {"to", nodeId(to)}};
    }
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
  ExtraOperands extra;
  bool VisitCallExpr(CallExpr *call) {
    if (resourceOperands) {
      if (const auto *callee = call->getDirectCallee()) {
        for (auto *declaration : callee->redecls()) {
          for (auto *parameter : declaration->parameters()) {
            if (!VisitParmVarDecl(parameter)) return false;
          }
        }
      }
    }
    return extra.observe(call, ctx);
  }
  llvm::json::Object expressions, scalarTypes, scalarConstants;
  std::set<const Expr *> literalBounds;
  static std::string nodeId(const void *node) {
    return "0x" + llvm::utohexstr(reinterpret_cast<uintptr_t>(node),true);
  }
  void capture(const Stmt *stmt) {
    if (resourceOperands && isa<IntegerLiteral, ImplicitCastExpr, CStyleCastExpr, UnaryOperator,
          BinaryOperator, DeclRefExpr, MemberExpr, ArraySubscriptExpr, ConditionalOperator,
          ParenExpr, CallExpr, UnaryExprOrTypeTraitExpr>(stmt)) {
      const auto type = cast<Expr>(stmt)->getType();
      const auto canonical = type.getCanonicalType().getUnqualifiedType();
      if (canonical->isBuiltinType() && canonical->isIntegerType() && !canonical->isBooleanType()
          && ctx.getIntWidth(canonical) <= 64 && !(isa<IntegerLiteral>(stmt) && literalBounds.count(cast<Expr>(stmt)))) {
        if (const auto value = cast<Expr>(stmt)->getIntegerConstantExpr(ctx)) {
          llvm::SmallString<32> decimal;
          value->toString(decimal, 10);
          scalarConstants[nodeId(stmt)] = decimal.str().str();
        }
        scalarTypes[nodeId(stmt)] = llvm::json::Array{
          type.getAsString(ctx.getPrintingPolicy()), canonical.getAsString(ctx.getPrintingPolicy()),
          static_cast<int64_t>(ctx.getIntWidth(canonical)), canonical->isSignedIntegerType()};
      }
    }
    llvm::json::Object row;
    if (const auto *binary = dyn_cast<BinaryOperator>(stmt)) {
      row["opcode"] = binary->getOpcodeStr().str();
      extra.observe(binary);
    }
    else if (const auto *unary = dyn_cast<UnaryOperator>(stmt))
      row["opcode"] = UnaryOperator::getOpcodeStr(unary->getOpcode()).str();
    else if (const auto *member = dyn_cast<MemberExpr>(stmt)) {
      row["field"] = nodeId(member->getMemberDecl());
      row["name"] = member->getMemberDecl()->getNameAsString();
      row["arrow"] = member->isArrow();
    } else if (const auto *ref = dyn_cast<DeclRefExpr>(stmt)) {
      row["binding"] = nodeId(ref->getDecl());
      row["name"] = ref->getDecl()->getNameAsString();
    } else if (const auto *v = dyn_cast<IntegerLiteral>(stmt)) {
      llvm::SmallString<32> spelling;
      v->getValue().toString(spelling, 10, false);
      row["integer"] = spelling.str().str();
    }
    else if (const auto *cast = dyn_cast<CastExpr>(stmt))
      row["conversion"] = cast->getCastKindName();
    else if (!isa<CallExpr, IfStmt, ReturnStmt, CompoundStmt, SwitchStmt, CaseStmt, DefaultStmt, ForStmt>(stmt)) return;
    row["kind"] = stmt->getStmtClassName();
    llvm::json::Array edges;
    for (const auto *child : stmt->children()) {
      if (child) edges.push_back(nodeId(child));
      else if (isa<ForStmt>(stmt)) edges.push_back(nullptr);
    }
    row["edges"] = std::move(edges);
    if (isa<IntegerLiteral>(stmt) && literalBounds.count(cast<Expr>(stmt)))
      row["literal_array_bound"] = true;
    expressions[nodeId(stmt)] = std::move(row);
  }
  llvm::json::Object sizes, branches;
  bool VisitUnaryExprOrTypeTraitExpr(UnaryExprOrTypeTraitExpr *expr) {
    if (!resourceOperands || expr->getKind() != UETT_SizeOf) return true;
    const auto type = expr->getTypeOfArgument();
    if (!type->isObjectType() || type->isIncompleteType() || type->isVariablyModifiedType()) return false;
    const auto *record = type->getAsRecordDecl();
    sizes[nodeId(expr)] = llvm::json::Object{
        {"type",type.getCanonicalType().getAsString()},
        {"record",record ? nodeId(record->getCanonicalDecl()) : ""},
        {"definition",record && record->getDefinition() ? nodeId(record->getDefinition()) : ""},
        {"bytes",ctx.getTypeSizeInChars(type).getQuantity()}};
    return true;
  }
  bool VisitIfStmt(IfStmt *branch) {
    if (resourceOperands)
      branches[nodeId(branch)] = llvm::json::Array{nodeId(branch->getCond()), nodeId(branch->getThen()),
          branch->getElse() ? llvm::json::Value(nodeId(branch->getElse())) : llvm::json::Value(nullptr)};
    return true;
  }
  bool VisitForStmt(ForStmt *loop) {
    if (!resourceOperands) return true;
    if (loop->getConditionVariable()) return false;
    auto id = [](const Stmt *statement) -> llvm::json::Value {
      return statement ? llvm::json::Value(nodeId(statement)) : llvm::json::Value(nullptr);
    };
    branches[nodeId(loop)] = llvm::json::Array{ id(loop->getInit()), id(loop->getCond()),
        id(loop->getInc()), id(loop->getBody()) };
    return true;
  }
  llvm::json::Object layouts;
  bool VisitMemberExpr(MemberExpr *member) {
    if (!captureLayout) return true;
    const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    if (!field || field->isBitField()) return true;
    const auto *embedded = field->getType()->getAsRecordDecl();
    if (embedded && embedded->getDefinition())
      layouts[nodeId(member)] = llvm::json::Object{
          {"parent", nodeId(field->getParent())}, {"field", nodeId(field)},
          {"embedded", nodeId(embedded->getDefinition())},
          {"bit_offset", static_cast<int64_t>(ctx.getFieldOffset(field))}};
    return true;
  }
  bool VisitOffsetOfExpr(OffsetOfExpr *expr) {
    if (!captureLayout) return true;
    if (expr->getNumComponents() != 1 || expr->getNumExpressions() != 0 ||
        expr->getComponent(0).getKind() != OffsetOfNode::Field) return false;
    const auto *field = expr->getComponent(0).getField();
    const auto *record = expr->getTypeSourceInfo()->getType()->getAsRecordDecl();
    if (!record || record->getDefinition() != field->getParent() || field->isBitField()) return false;
    auto type = ctx.getCanonicalTagType(record);
    auto bits = ctx.getFieldOffset(field);
    if (bits % ctx.getCharWidth() != 0) return false;
    layouts[nodeId(expr)] = llvm::json::Object{
        {"record",nodeId(record->getDefinition())},{"field",nodeId(field)},
        {"offset",static_cast<int64_t>(bits / ctx.getCharWidth())},
        {"extent",ctx.getTypeSizeInChars(type).getQuantity()}};
    return true;
  }
  bool VisitStmt(Stmt *stmt) {
    capture(stmt);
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
  bool literalArrays;
  bool captureLayout;
  bool resourceOperands;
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
    llvm::json::Object report, operands, expressions, windowOps, layouts, sizes, branches, scalarTypes, scalarConstants;
    for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
      if (isa<FileScopeAsmDecl>(decl) || decl->hasAttr<AliasAttr>() || decl->hasAttr<IFuncAttr>()) {
        diags.Report(decl->getLocation(),id);
        return;
      }
      auto *fn = dyn_cast<FunctionDecl>(decl);
      if (!fn || !selected.count(fn->getNameAsString())) continue;
      Syntax audit(ctx, selected.count("--literal-array-bounds"), selected.count("--layout-operands"),
                   selected.count("--resource-operands"));
      if (!audit.TraverseDecl(fn)) {
        diags.Report(fn->getLocation(),id);
        return;
      }
      if (fn->doesThisDeclarationHaveABody()) {
        scalarConstants[fn->getNameAsString()] = std::move(audit.scalarConstants);
        scalarTypes[fn->getNameAsString()] = std::move(audit.scalarTypes);
        sizes[fn->getNameAsString()] = std::move(audit.sizes);
        branches[fn->getNameAsString()] = std::move(audit.branches);
        layouts[fn->getNameAsString()] = std::move(audit.layouts);
        report[fn->getNameAsString()] = std::move(audit.events);
        windowOps[fn->getNameAsString()] = std::move(audit.extra.windowOps);
        expressions[fn->getNameAsString()] = std::move(audit.expressions);
        operands[fn->getNameAsString()] = std::move(audit.extra.callOperands);
      }
    }
    std::error_code ec;
    llvm::raw_fd_ostream out(path,ec);
    if (ec) { diags.Report(id); return; }
    out << llvm::json::Value(llvm::json::Object{{"scalar_constants",std::move(scalarConstants)},{"scalar_types",std::move(scalarTypes)},{"sizes",std::move(sizes)},{"branches",std::move(branches)},{"events",std::move(report)},{"layouts",std::move(layouts)},{"expressions",std::move(expressions)},{"window_ops",std::move(windowOps)},{"call_operands",std::move(operands)},{"include_probes",std::move(probes)}});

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
#ifndef CRUST_AUDIT_ACTION
#define CRUST_AUDIT_ACTION "crust-admission-audit"
#endif
FrontendPluginRegistry::Add<Action> registration(CRUST_AUDIT_ACTION,"audit C declarators and AST events");
}
