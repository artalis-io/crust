#pragma once
// The admission audit consumer shared by the Clang audit plugin (audit.cpp) and the
// native configured route (src/frontend/native_route.cpp).
// Runs alongside Clang's JSON dumper in the same CompilerInstance.
#include "direct_return.hpp"
#include "link_interface.hpp"
#include "unused_enum.hpp"
#include "clang/AST/ASTConsumer.h"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Attr.h"
#include "clang/AST/Decl.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Lex/PPCallbacks.h"
#include "clang/Lex/MacroArgs.h"
#include "clang/Lex/Preprocessor.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/JSON.h"
#include "llvm/Support/raw_ostream.h"
#include <algorithm>
#include <set>

#ifdef CRUST_CONFIGURED_LOWER
#include "../frontend/lowering.hpp"
#endif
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
  explicit Syntax(ASTContext &ctx, bool literalArrays, bool layout, bool resources, bool scoped)
      : ctx(ctx), literalArrays(literalArrays), captureLayout(layout), resourceOperands(resources), scopedAdmission(scoped) {}
  SourceLocation refusalLocation;
  std::string refusalReason;
  bool refuse(SourceLocation loc, std::string reason) {
    refusalLocation = loc;
    refusalReason = std::move(reason);
    return false;
  }
  bool VisitParmVarDecl(ParmVarDecl *param) {
    auto type = param->getOriginalType();
    if (type->isArrayType() || type->isFunctionType() || type->isVariablyModifiedType())
      return refuse(param->getLocation(), "adjusted or variably modified parameter");
    return true;
  }
  std::set<const void *> inferredStringBounds;
  bool VisitVarDecl(VarDecl *var) {
    if (!scopedAdmission || !var->isStaticLocal() || !var->getTypeSourceInfo() || var->hasAttrs()) return true;
    auto loc = var->getTypeSourceInfo()->getTypeLoc().getAs<IncompleteArrayTypeLoc>();
    const auto *literal = dyn_cast_or_null<StringLiteral>(var->getInit());
    const auto *array = ctx.getAsConstantArrayType(var->getType());
    if (loc && literal && literal->isOrdinary() && array &&
        ctx.hasSameType(array->getElementType(), ctx.CharTy.withConst()) &&
        array->getSize() == static_cast<uint64_t>(literal->getLength()) + 1)
      inferredStringBounds.insert(loc.getOpaqueData());
    return true;
  }
  bool VisitTypeLoc(TypeLoc loc) {
    if (inferredStringBounds.count(loc.getOpaqueData()) && loc.getAs<IncompleteArrayTypeLoc>())
      return true;
    if (loc.getType()->isVariablyModifiedType()) return refuse(loc.getBeginLoc(), "variably modified declarator");
    // JSON may omit effects embedded in declarators or type expressions.
    switch (loc.getTypeLocClass()) {
    case TypeLoc::ConstantArray: {
      const Expr *bound = loc.castAs<ConstantArrayTypeLoc>().getSizeExpr();
      if (!literalArrays || !bound || !isa<IntegerLiteral>(bound))
        return refuse(loc.getBeginLoc(), "array declarator without an admitted explicit literal bound");
      literalBounds.insert(bound);
      return true;
    }
    case TypeLoc::Builtin: case TypeLoc::Record: case TypeLoc::Typedef:
    case TypeLoc::Pointer: case TypeLoc::Qualified: case TypeLoc::FunctionProto:
    case TypeLoc::Paren: return true;
    default: return refuse(loc.getBeginLoc(), "unsupported type spelling for " + loc.getType().getAsString());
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
    if (decl->hasAttrs()) return refuse(decl->getLocation(),
        std::string("unsupported declaration attribute ") + (*decl->attr_begin())->getSpelling());
    return true;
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
  // Assignment-local ABI operands. The key denotes the executed assignment,
  // while its children retain the converted RHS and the destination base.
  bool VisitBinaryOperator(BinaryOperator *assignment) {
    if (!captureLayout || assignment->getOpcode() != BO_Assign) return true;
    const auto *member = dyn_cast<MemberExpr>(assignment->getLHS());
    if (!member || !member->isArrow()) return true;
    const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    if (!field || field->isBitField() || !field->getParent()->isStruct()) return true;
    // Keep the actual assignment, its converted RHS, and the call producing
    // that RHS distinct even when two fields have the same pointer type.
    if (member->getType()->isPointerType()) {
      const auto *cast = dyn_cast<ImplicitCastExpr>(assignment->getRHS());
      const auto *call = cast && cast->getCastKind() == CK_BitCast
                             ? dyn_cast<CallExpr>(cast->getSubExpr()) : nullptr;
      if (call && call->getDirectCallee() && call->getNumArgs() == 1) {
        layouts[nodeId(assignment)] = llvm::json::Object{
            {"kind", "pointer_call_assignment"}, {"base", nodeId(member->getBase())},
            {"destination", nodeId(member)}, {"operand", nodeId(cast)},
            {"call", nodeId(call)}, {"callee", nodeId(call->getDirectCallee())},
            {"argument", nodeId(call->getArg(0))}, {"field", nodeId(field)},
            {"parent", nodeId(field->getParent())},
            {"ordinal", static_cast<int64_t>(field->getFieldIndex())}};
      }
      return true;
    }
    if (!ctx.hasSameType(member->getType(), ctx.IntTy) ||
        !ctx.hasSameType(assignment->getRHS()->getType(), ctx.IntTy)) return true;
    const auto *record = field->getParent();
    const auto recordType = ctx.getCanonicalTagType(record);
    layouts[nodeId(assignment)] = llvm::json::Object{
        {"kind", "member_assignment"}, {"base", nodeId(member->getBase())},
        {"destination", nodeId(member)}, {"operand", nodeId(assignment->getRHS())},
        {"parent", nodeId(record)}, {"field", nodeId(field)},
        {"ordinal", static_cast<int64_t>(field->getFieldIndex())},
        {"bit_offset", static_cast<int64_t>(ctx.getFieldOffset(field))},
        {"width_bits", static_cast<int64_t>(ctx.getTypeSize(field->getType()))},
        {"align_bits", static_cast<int64_t>(ctx.getTypeAlign(field->getType()))},
        {"record_bits", static_cast<int64_t>(ctx.getTypeSize(recordType))},
        {"record_align_bits", static_cast<int64_t>(ctx.getTypeAlign(recordType))}};
    return true;
  }
  bool VisitMemberExpr(MemberExpr *member) {
    if (!captureLayout) return true;
    const auto *field = dyn_cast<FieldDecl>(member->getMemberDecl());
    if (!field || field->isBitField()) return true;
    const auto *embedded = field->getType()->getAsRecordDecl();
    if (field->getType()->isIntegerType())
      layouts[nodeId(member)] = llvm::json::Object{
          {"parent", nodeId(field->getParent())}, {"field", nodeId(field)},
          {"bit_offset", static_cast<int64_t>(ctx.getFieldOffset(field))}};
    else if (embedded && embedded->getDefinition())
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
  bool scopedAdmission;
};

struct Probes : PPCallbacks {
  llvm::json::Array &log;
  DiagnosticsEngine &diags;
  std::vector<SourceLocation> &extensions;
  Probes(llvm::json::Array &log, DiagnosticsEngine &diags, std::vector<SourceLocation> &extensions)
      : log(log), diags(diags), extensions(extensions) {}
  void HasInclude(SourceLocation, llvm::StringRef name, bool angled, OptionalFileEntryRef entry,
                  SrcMgr::CharacteristicKind) override {
    log.push_back(llvm::json::Object{{"header",name.str()},{"angled",angled},{"found",bool(entry)}});
  }
  void MacroExpands(const Token &tok, const MacroDefinition &definition, SourceRange range,
                    const MacroArgs *args) override {
    auto *identifier = tok.getIdentifierInfo();
    if (!identifier) return;
    const auto *macro = definition.getMacroInfo();
    if (macro && macro->isVariadic() &&
        (macro->hasCommaPasting() || (args && args->isVarargsElidedUse())))
      extensions.push_back(range.getBegin());
    auto name = identifier->getName();
    if (name == "__TIME__" || name == "__DATE__" || name == "__TIMESTAMP__")
      diags.Report(range.getBegin(),diags.getCustomDiagID(DiagnosticsEngine::Error,
          "CR852: time-dependent preprocessing is unsupported"));
  }
};

#ifdef CRUST_CONFIGURED_LOWER
// Configured lowering of the one selected definition against its bound function
// contracts. This is the only configured-lowering implementation: the audit plugin
// (`crust-contracts`) and the native `crust verify` route both run it, through the
// same `Audit` consumer. Returns false after reporting a diagnostic.
inline bool lowerConfigured(ASTContext &ctx, const std::set<std::string> &selected, const llvm::json::Object &report,
                            DiagnosticsEngine &diags, unsigned id, llvm::json::Object &lowered,
                            llvm::json::Object &boundInspections) {
    for (const auto &option : selected) {
      if (option.compare(0, 8, "--lower=") != 0) continue;
      using namespace crust::frontend;
      if (report.size() != 1) { diags.Report(id) << "expected one selected definition"; return false; }
      const auto name = report.begin()->first.str();
      BoundEffects contracts;
      if (!bindContracts(ctx, option.substr(8).c_str(), contracts, name)) {
        diags.Report(id) << ("contract declaration binding failed for " + name); return false;
      }
      for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
        auto *fn = dyn_cast<FunctionDecl>(decl);
        if (fn && fn->doesThisDeclarationHaveABody() && fn->getName() == name) {
          auto effect = contracts.find(fn->getCanonicalDecl());
          if (effect != contracts.end() && (effect->second.closedScalar || effect->second.exclusiveReceiver)) {
            Summaries summaries;
            std::set<const FunctionDecl *> returns;
            Lower lower(ctx,summaries,returns);
            for (auto *external : ctx.getTranslationUnitDecl()->decls())
              if (auto *f = dyn_cast<FunctionDecl>(external); f &&
                  selected.count("--interface="+f->getNameAsString()) && !f->doesThisDeclarationHaveABody())
                lower.externalDeclaration = f;
            lower.bound = &contracts;
            lower.program.scalarSignatureBits = ctx.getIntWidth(ctx.IntTy);
            const bool ok = effect->second.exclusiveReceiver ? lower.receiverBody(fn,effect->second.exclusiveReceiver) :
                lower.body(fn) && lower.localBodies();
            if (!ok) { diags.Report(fn->getLocation(),id) << lower.error.message; return false; }
            llvm::json::Array trust;
            for (const auto& t : lower.trust) trust.push_back(t);
            llvm::json::Object imports;
            for (auto [f,pc] : lower.externalEntries) imports[Syntax::nodeId(f)] = pc;
            if (const auto form = crust::checkInstructionForms(lower.program); !form.code.empty()) {
              diags.Report(fn->getLocation(),id) << ("lowered graph violates the instruction forms: " + form.message);
              return false;
            }
            llvm::json::Object module{{"ir",crust::dump(lower.program)},{"trust",std::move(trust)}};
            if (!imports.empty()) module["unresolved_entries"] = std::move(imports);
            lowered[name] = std::move(module);
            continue;
          }
          if (effect != contracts.end() && effect->second.inspection) {
            const auto &read = *effect->second.inspection;
            const auto *record = read.field->getParent();
            boundInspections[name] = llvm::json::Object{
                {"source", read.source->getFunctionScopeIndex()},
                {"parameter_decl", Syntax::nodeId(read.source)},
                {"record_decl", Syntax::nodeId(record)}, {"field_decl", Syntax::nodeId(read.field)},
                {"member", read.field->getNameAsString()}, {"ordinal", read.field->getFieldIndex()},
                {"offset_bits", static_cast<int64_t>(ctx.getFieldOffset(read.field))},
                {"width_bits", ctx.getIntWidth(read.field->getType())}, {"type", scalarSignatureType(ctx,read.field->getType())}, {"on_null", read.onNull}};
            Summaries summaries;
            std::set<const FunctionDecl *> returns;
            Lower lower(ctx, summaries, returns);
            lower.inspection = &read;
            lower.bound = &contracts;
            lower.configured = true;
            for (auto *param : fn->parameters())
              if (!lower.addParameter(fn, param)) {
                diags.Report(param->getLocation(),id) << "unsupported inspection parameter";
                return false;
              }
            if (!lower.body(fn)) {
              diags.Report(fn->getLocation(),id) << lower.error.message;
              return false;
            }
            boundInspections[name].getAsObject()->try_emplace("ir", crust::dump(lower.program));
            continue;
          }
        }
        if (!fn || !fn->doesThisDeclarationHaveABody() || fn->getName() != name ||
            !contracts.count(fn->getCanonicalDecl()) || annotation(fn) != "crust.verified" ||
            !fn->getReturnType()->isVoidType()) continue;
        Summaries summaries;
        std::set<const FunctionDecl *> returns;
        Lower lower(ctx, summaries, returns);
        lower.bound = &contracts;
        lower.configured = true;
        for (auto *param : fn->parameters()) {
          if (!lower.addParameter(fn, param)) { diags.Report(param->getLocation(),id) << lower.error.message; return false; }
        }
        if (lower.incomingOwners.empty() || !lower.body(fn)) {
          diags.Report(fn->getLocation(), diags.getCustomDiagID(DiagnosticsEngine::Error,
                       "unsupported configured lowering: %0")) << lower.error.message;
          return false;
        }
        llvm::json::Array trust, owners;
        for (const auto &entry : lower.trust) trust.push_back(entry);
        for (const auto &owner : lower.incomingOwners) owners.push_back(static_cast<int64_t>(owner.position()));
        lowered[name] = llvm::json::Object{{"ir", crust::dump(lower.program)},
                                          {"trust", std::move(trust)}, {"consumes", std::move(owners)}, {"entry_contract", lower.entryContract(fn)}};
      }
      if (lowered.size() + boundInspections.size() != 1) { diags.Report(id) << ("no configured lowering for " + name); return false; }
    }
  return true;
}
#endif

class Audit : public ASTConsumer {
public:
  Audit(std::string path, std::set<std::string> selected, CompilerInstance &ci)
      : path(std::move(path)), selected(std::move(selected)) {
    if (this->selected.count("--scoped-admission")) unusedEnums.observe(ci, this->selected.count("--unused-enum-retry"));
    ci.getPreprocessor().addPPCallbacks(std::make_unique<Probes>(probes,ci.getDiagnostics(),extensions));
  }
  void HandleTranslationUnit(ASTContext &ctx) override {
    if (!unusedEnums.check(ctx, selected)) return;
    auto &diags = ctx.getDiagnostics();
    unsigned id = diags.getCustomDiagID(DiagnosticsEngine::Error,
        "CR851: %0");
    llvm::json::Object interfaces, directReturns, report, operands, expressions, windowOps, layouts, sizes, branches, scalarTypes, scalarConstants;
    for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
      if (isa<FileScopeAsmDecl>(decl) || decl->hasAttr<AliasAttr>() || decl->hasAttr<IFuncAttr>()) {
        diags.Report(decl->getLocation(),id) << "translation-unit assembly or linker redirection";
        return;
      }
      auto *fn = dyn_cast<FunctionDecl>(decl);
      if (fn && selected.count("--interface="+fn->getNameAsString())) {
        auto descriptor = crust::admission::linkInterface(ctx,fn);
        if (!descriptor) { diags.Report(fn->getLocation(),id) << "unsupported external resource interface"; return; }
        interfaces[fn->getNameAsString()] = std::move(*descriptor);
      }
      if (!fn || !selected.count(fn->getNameAsString())) continue;
      Syntax audit(ctx, selected.count("--literal-array-bounds"), selected.count("--layout-operands"),
                   selected.count("--resource-operands"), selected.count("--scoped-admission"));
      if (!audit.TraverseDecl(fn)) {
        diags.Report(audit.refusalLocation.isValid() ? audit.refusalLocation : fn->getLocation(), id)
            << ((audit.refusalReason.empty() ? "unsupported source operand" : audit.refusalReason)
                + " while auditing " + fn->getNameAsString());
        return;
      }
      if (fn->doesThisDeclarationHaveABody()) {
        // A standalone verified identity return admits only one plain struct
        // pointer input. Wider permission and package effects stay with their
        // existing checkers. Record only a whole-body declaration judgment.
        if (fn->getNumParams() == 1 && !fn->isVariadic() &&
            fn->getType()->getAs<FunctionProtoType>()) {
          auto type = fn->getParamDecl(0)->getOriginalType();
          if (!type.hasQualifiers() && type->isPointerType() &&
              type->getPointeeType()->isStructureType() &&
              !type->getPointeeType().hasQualifiers() &&
              ctx.hasSameType(type, fn->getReturnType()) &&
              crust::source::checkReturnedSource({fn, fn->getParamDecl(0), crust::source::ParameterEffect::ReturnShared, crust::source::Evidence::Definition}, ctx) == crust::source::ReturnBody::Established)
            directReturns[fn->getNameAsString()] = 0;
        }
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
    if (selected.count("--scoped-admission") && !extensions.empty()) {
      // Allow the variadic extension only at the start of an executable
      // statement in another definition. Use its outermost expansion site:
      // physical line containment could also admit a directive or declaration.
      std::set<unsigned> unrelatedStatements;
      const auto &sm = ctx.getSourceManager();
      for (const auto *d : ctx.getTranslationUnitDecl()->decls()) {
        const auto *other = dyn_cast<FunctionDecl>(d);
        if (!other || selected.count(other->getNameAsString()) || !other->doesThisDeclarationHaveABody()) continue;
        const auto *body = dyn_cast<CompoundStmt>(other->getBody());
        if (!body || !body->getLBracLoc().isFileID() || !body->getRBracLoc().isFileID()) continue;
        auto [file, start] = sm.getDecomposedLoc(body->getLBracLoc());
        auto [endFile, end] = sm.getDecomposedLoc(body->getRBracLoc());
        if (file != endFile) continue;
        std::vector<const Stmt *> work{body};
        while (!work.empty()) {
          const auto *stmt = work.back();
          work.pop_back();
          if (!stmt) continue;
          if (!isa<DeclStmt, CompoundStmt>(stmt) && stmt->getBeginLoc().isMacroID()) {
            auto loc = sm.getExpansionLoc(stmt->getBeginLoc());
            auto [expFile, offset] = sm.getDecomposedLoc(loc);
            if (expFile == file && start < offset && offset < end)
              unrelatedStatements.insert(loc.getRawEncoding());
          }
          for (const auto *child : stmt->children()) work.push_back(child);
        }
      }
      for (auto loc : extensions) {
        if (!unrelatedStatements.count(sm.getExpansionLoc(loc).getRawEncoding())) {
          diags.Report(sm.getExpansionLoc(loc), id) << "GNU variadic expansion outside an independently located unrelated body expression";
          return;
        }
      }
    }
    llvm::json::Object lowered, boundInspections;
#ifdef CRUST_CONFIGURED_LOWER
    if (!lowerConfigured(ctx, selected, report, diags, id, lowered, boundInspections)) return;
#endif
    std::error_code ec;
    llvm::raw_fd_ostream out(path,ec);
    if (ec) { diags.Report(id) << ec.message(); return; }
    out << llvm::json::Value(llvm::json::Object{{"link_interfaces",std::move(interfaces)},{"bound_inspections",std::move(boundInspections)},{"lowered",std::move(lowered)},{"direct_returns",std::move(directReturns)},{"scalar_constants",std::move(scalarConstants)},{"scalar_types",std::move(scalarTypes)},{"sizes",std::move(sizes)},{"branches",std::move(branches)},{"events",std::move(report)},{"layouts",std::move(layouts)},{"expressions",std::move(expressions)},{"window_ops",std::move(windowOps)},{"call_operands",std::move(operands)},{"include_probes",std::move(probes)}});

  }
private:
  crust::admission::UnusedEnums unusedEnums;
  std::vector<SourceLocation> extensions;
  llvm::json::Array probes;
  std::string path;
  std::set<std::string> selected;
};

}  // namespace
