// Research-only Clang observer. Run in one repository with an absolute primary filename.
#include "clang/AST/RecursiveASTVisitor.h"
#include "clang/AST/Attr.h"
#include "clang/Frontend/CompilerInstance.h"
#include "clang/Frontend/FrontendPluginRegistry.h"
#include "clang/Lex/PPCallbacks.h"
#include <iostream>
using namespace clang;
namespace {
struct Sites {
  SourceManager &sm;
  std::string repo, fn;
  std::string file(SourceLocation loc) {
    auto name = sm.getFilename(sm.getExpansionLoc(loc));
    if (!name.consume_front(repo) || !name.consume_front("/") || name.starts_with("vendor/")) return {};
    return name.str();
  }
  void put(SourceLocation loc, llvm::StringRef kind, llvm::StringRef detail = {}) {
    auto f = file(loc); if (f.empty()) return;
    auto l = sm.getExpansionLoc(loc);
    std::cout << f << '\t' << sm.getSpellingLineNumber(l) << '\t' << sm.getSpellingColumnNumber(l)
              << '\t' << fn << '\t' << kind.str() << '\t' << detail.str() << '\n';
  }
};
struct PP : PPCallbacks {
  Sites &s;
  explicit PP(Sites &s):s(s){}
  void MacroExpands(const Token &t,const MacroDefinition &,SourceRange r,const MacroArgs *) override {
    s.put(r.getBegin(),"macro_expansion",t.getIdentifierInfo()->getName());
  }
};
struct Walk : RecursiveASTVisitor<Walk> {
  Sites &s;
  explicit Walk(Sites &s):s(s){}
  bool TraverseDecl(Decl *d) {
    if (!d) return true;
    if (!isa<TranslationUnitDecl>(d) && s.file(d->getLocation()).empty()) return true;
    auto saved=s.fn;
    if(auto *f=dyn_cast<FunctionDecl>(d); f && f->doesThisDeclarationHaveABody()){
      s.fn=s.file(f->getLocation())+":"+std::to_string(s.sm.getExpansionLineNumber(f->getLocation()))+":"+f->getNameAsString();
      s.put(f->getLocation(),"definition",std::to_string(s.sm.getExpansionLineNumber(f->getEndLoc())));
    }
    auto ok=RecursiveASTVisitor<Walk>::TraverseDecl(d);s.fn=saved;return ok;
  }
  bool VisitDecl(Decl *d){
    auto l=d->getLocation();
    if(auto *r=dyn_cast<RecordDecl>(d);r && r->isCompleteDefinition()){
      s.put(l,r->isUnion()?"union":"struct");
      if(r->hasFlexibleArrayMember())s.put(l,"flexible_array");
    }
    if(auto *f=dyn_cast<FunctionDecl>(d);f && f->isVariadic())s.put(l,"variadic");
    if(auto *v=dyn_cast<ValueDecl>(d);v && !isa<FunctionDecl>(d)){
      auto t=v->getType();
      if(t->isPointerType())s.put(l,"pointer_decl",t->isFunctionPointerType()?"function":t->getPointeeType().isConstQualified()?"const_pointee":"object_or_void");
      if(t->isArithmeticType())s.put(l,"scalar_decl",t.getCanonicalType().getAsString());
      if(t->isAtomicType())s.put(l,"atomic_type");
      if(t->isVectorType())s.put(l,"vector_type");
      if(isa<FieldDecl>(v) && t->isRecordType())s.put(l,"aggregate_field");
    }
    if(auto *v=dyn_cast<VarDecl>(d);v && v->getTLSKind()!=VarDecl::TLS_None)s.put(l,"thread_local");
    for(auto *a:d->attrs())if(!a->isImplicit())s.put(l,"attribute",a->getSpelling()?a->getSpelling():"?");
    return true;
  }
  bool VisitStmt(Stmt *v){
    auto l=v->getBeginLoc();
    if(auto *b=dyn_cast<BinaryOperator>(v)){
      auto op=b->getOpcode();
      s.put(b->getOperatorLoc(),b->isAssignmentOp()?"assignment":b->isLogicalOp()?"short_circuit":
            b->isBitwiseOp()||b->isShiftOp()?"bitwise":b->isAdditiveOp()||b->isMultiplicativeOp()?"arithmetic":"other_binary",b->getOpcodeStr());
      if((b->isAdditiveOp() || op==BO_AddAssign || op==BO_SubAssign)&&(b->getLHS()->getType()->isPointerType()||b->getRHS()->getType()->isPointerType()))s.put(l,"pointer_arithmetic");
      if(b->isAssignmentOp() && b->getLHS()->getType().isVolatileQualified())s.put(l,"volatile_write");
      if(b->isCompoundAssignmentOp())s.put(l,"compound_assignment",b->getOpcodeStr());
      if(b->isAssignmentOp() && isa<BinaryOperator>(b->getRHS()->IgnoreParenImpCasts()) &&
          cast<BinaryOperator>(b->getRHS()->IgnoreParenImpCasts())->isAssignmentOp())s.put(l,"nested_assignment");
    }
    if(auto *u=dyn_cast<UnaryOperator>(v);u && u->isIncrementDecrementOp()){
      s.put(l,"inc_dec",u->getOpcodeStr(u->getOpcode()));
      if(u->getSubExpr()->getType()->isPointerType())s.put(l,"pointer_arithmetic");
    }
    if(auto *u=dyn_cast<UnaryOperator>(v)){
      if(u->getOpcode()==UO_Deref)s.put(l,"dereference");
      if(u->getOpcode()==UO_AddrOf)s.put(l,"address_of");
    }
    if(auto *m=dyn_cast<MemberExpr>(v))s.put(l,"member",m->isArrow()?"arrow":"dot");
    if(auto *c=dyn_cast<CastExpr>(v)){
      auto k=c->getCastKind();
      if(k==CK_IntegralCast || k==CK_IntegralToBoolean || k==CK_IntegralToFloating || k==CK_FloatingToIntegral)s.put(l,"integer_conversion",c->getSubExpr()->getType().getCanonicalType().getAsString()+" -> "+c->getType().getCanonicalType().getAsString());
      if(k==CK_BitCast && c->getType()->isPointerType())s.put(l,"pointer_cast");
      if(k==CK_PointerToIntegral||k==CK_IntegralToPointer)s.put(l,"pointer_integer",c->getCastKindName());
      if(k==CK_LValueToRValue && c->getSubExpr()->getType().isVolatileQualified())s.put(l,"volatile_read");
    }
    if(auto *m=dyn_cast<MemberExpr>(v);m && m->getMemberDecl()->getDeclContext()->isRecord() &&
       cast<RecordDecl>(m->getMemberDecl()->getDeclContext())->isUnion())s.put(l,"union_member");
    if(auto *c=dyn_cast<CallExpr>(v)){
      if(auto *f=c->getDirectCallee()){s.put(l,"direct_call",f->getNameAsString());if(f->getBuiltinID())s.put(l,"builtin",f->getNameAsString());}
      else s.put(l,"indirect_call");
    }
    if(isa<AsmStmt,AtomicExpr,ForStmt,WhileStmt,DoStmt,SwitchStmt,GotoStmt,LabelStmt,ArraySubscriptExpr,InitListExpr,CompoundLiteralExpr,DesignatedInitExpr,ConditionalOperator>(v))
      s.put(l,v->getStmtClassName());
    return true;
  }
};
class Audit : public ASTConsumer {
  Sites s;
public:
  Audit(CompilerInstance &c,std::string r):s{c.getSourceManager(),r,{}}{
    c.getPreprocessor().addPPCallbacks(std::make_unique<PP>(s));
  }
  void HandleTranslationUnit(ASTContext &c) override {if(!c.getDiagnostics().hasErrorOccurred()) Walk(s).TraverseDecl(c.getTranslationUnitDecl());}
};
class Action : public PluginASTAction{
  std::string root;
  bool ParseArgs(const CompilerInstance &,const std::vector<std::string>&args) override {if(args.size()!=1)return false;root=args[0];return true;}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &c,llvm::StringRef)override{return std::make_unique<Audit>(c,root);}
};
FrontendPluginRegistry::Add<Action> x("census","research census");
}
