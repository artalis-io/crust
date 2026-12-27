// Standalone Clang inventory plugin. No contracts, target names or proof decisions.
#include <clang/AST/ASTConsumer.h>
#include <clang/AST/ASTContext.h>
#include <clang/AST/Expr.h>
#include <clang/AST/RecordLayout.h>
#include <clang/Basic/SourceManager.h>
#include <clang/Frontend/FrontendPluginRegistry.h>
#include <llvm/Support/JSON.h>
#include <map>
using namespace clang;
using Object = llvm::json::Object;
using Array = llvm::json::Array;

namespace {
struct Inventory {
  ASTContext &ctx;
  SourceManager &sm;
  PrintingPolicy policy;
  Object records;
  std::map<const Stmt *, int> ids;
  int next = 0;
  Inventory(ASTContext &c) : ctx(c), sm(c.getSourceManager()), policy(c.getPrintingPolicy()) {}

  unsigned offset(SourceLocation l) { return sm.getFileOffset(sm.getExpansionLoc(l)); }
  std::string key(const Decl *d) {
    auto l = sm.getExpansionLoc(d->getLocation());
    return sm.getFilename(l).str() + ":" + std::to_string(offset(l));
  }
  Object type(QualType q) {
    auto plain = q.getCanonicalType();
    Object t{{"spelling",q.getAsString(policy)},{"canonical",plain.getAsString(policy)}};
    if (!q->isPlaceholderType() && !q->isIncompleteType() && !q->isFunctionType() && !q->isVariablyModifiedType()) {
      t["bits"] = ctx.getTypeSize(q);
      t["alignBits"] = ctx.getTypeAlign(q);
    }
    if (q->isIntegerType()) t["signed"] = q->isSignedIntegerType();
    if (q->isPointerType()) t["pointee"] = type(q->getPointeeType());
    if (auto *r = q->getAsRecordDecl()) {
      auto *def = r->getDefinition();
      t["record"] = key(def ? def : r);
      if (def && !records.get(key(def))) {
        records[key(def)] = nullptr; // Break recursive references.
        const auto &layout = ctx.getASTRecordLayout(def);
        Array fields;
        for (auto *f : def->fields())
          fields.push_back(Object{{"name",f->getNameAsString()},{"decl",key(f)},{"type",type(f->getType())},
            {"offsetBits",layout.getFieldOffset(f->getFieldIndex())},{"bitfield",f->isBitField()}});
        auto l = sm.getExpansionLoc(def->getBeginLoc());
        records[key(def)] = Object{{"name",def->getNameAsString()},{"line",sm.getExpansionLineNumber(l)},
          {"column",sm.getExpansionColumnNumber(l)},{"union",def->isUnion()},
          {"bits",layout.getSize().getQuantity()*ctx.getCharWidth()},{"alignBits",layout.getAlignment().getQuantity()*ctx.getCharWidth()},
          {"fields",std::move(fields)}};
      }
    }
    return t;
  }
  Object base(std::string kind, SourceRange r) {
    return Object{{"id",next++},{"kind",kind},{"begin",offset(r.getBegin())},{"end",offset(r.getEnd())},
      {"line",sm.getExpansionLineNumber(r.getBegin())}};
  }
  Object variable(const VarDecl *v) {
    Object n=base(v->getDeclKindName()+std::string("Decl"),v->getSourceRange());
    n["name"]=v->getNameAsString(); n["decl"]=key(v); n["type"]=type(v->getType());
    Array children;
    if (v->hasInit()) children.push_back(node(v->getInit()));
    n["children"]=std::move(children);
    return n;
  }
  Object node(const Stmt *s) {
    ids[s]=next;
    Object n=base(s->getStmtClassName(),s->getSourceRange());
    if (auto *e=dyn_cast<Expr>(s)) {
      n["type"]=type(e->getType());
      n["category"]=e->isLValue()?"lvalue":"prvalue";
    }
    if (auto *b=dyn_cast<BinaryOperator>(s)) n["op"]=b->getOpcodeStr();
    if (auto *b=dyn_cast<CompoundAssignOperator>(s)) {
      n["computeLeft"]=type(b->getComputationLHSType());
      n["computeResult"]=type(b->getComputationResultType());
    }
    if (auto *u=dyn_cast<UnaryOperator>(s)) {
      n["op"]=UnaryOperator::getOpcodeStr(u->getOpcode()); n["postfix"]=u->isPostfix();
    }
    if (auto *e=dyn_cast<CastExpr>(s)) n["cast"]=e->getCastKindName();
    if (auto *t=dyn_cast<UnaryExprOrTypeTraitExpr>(s)) {
      n["trait"]=getTraitSpelling(t->getKind());
      if (t->isArgumentType()) n["argumentType"]=type(t->getArgumentType());
    }
    if (auto *i=dyn_cast<IntegerLiteral>(s)) {
      llvm::SmallString<48> digits;
      i->getValue().toStringUnsigned(digits);
      n["literal"]=digits.str().str();
    }
    if (auto *d=dyn_cast<DeclRefExpr>(s)) {
      n["decl"]=key(d->getDecl()); n["name"]=d->getDecl()->getNameAsString();
    }
    if (auto *m=dyn_cast<MemberExpr>(s)) {
      n["decl"]=key(m->getMemberDecl()); n["name"]=m->getMemberDecl()->getNameAsString();
      n["arrow"]=m->isArrow();
    }
    if (auto *call=dyn_cast<CallExpr>(s)) {
      if (auto *f=call->getDirectCallee()) {
        n["callee"]=f->getNameAsString(); n["target"]=key(f);
      }
    }
    Array children;
    if (auto *d=dyn_cast<DeclStmt>(s)) {
      for (auto *decl:d->decls()) {
        if (auto *v=dyn_cast<VarDecl>(decl)) children.push_back(variable(v));
        else children.push_back(base("UnknownDecl",decl->getSourceRange()));
      }
    } else for (auto *c:s->children()) {
      if (c) children.push_back(node(c)); else children.push_back(nullptr);
    }
    n["children"]=std::move(children);
    return n;
  }

  // Statement graph. Branch expressions remain structured, including lazy RHS.
  Object edges;
  int flow(const Stmt *s,int tail,int brk=-2,int cont=-2) {
    int id=ids.at(s);
    Array out;
    if (auto *c=dyn_cast<CompoundStmt>(s)) {
      for (auto *v:llvm::reverse(c->body())) tail=flow(v,tail,brk,cont);
      out.push_back(tail);
    } else if (auto *i=dyn_cast<IfStmt>(s)) {
      out.push_back(flow(i->getThen(),tail,brk,cont));
      out.push_back(i->getElse()?flow(i->getElse(),tail,brk,cont):tail);
    } else if (auto *f=dyn_cast<ForStmt>(s)) {
      if (f->getInit() || f->getInc() || f->getCond()) out.push_back(-2);
      else out.push_back(flow(f->getBody(),id,tail,id));
    } else if (auto *d=dyn_cast<DoStmt>(s)) {
      int body=flow(d->getBody(),id,tail,id);
      out.push_back(body); out.push_back(tail);
      edges[std::to_string(id)]=std::move(out);
      return body;
    } else if (isa<BreakStmt>(s)) out.push_back(brk);
    else if (isa<ContinueStmt>(s)) out.push_back(cont);
    else if (isa<ReturnStmt>(s)) out.push_back(-1);
    else if (isa<Expr,DeclStmt>(s)) out.push_back(tail);
    else out.push_back(-2);
    edges[std::to_string(id)]=std::move(out);
    return id;
  }
  Object function(FunctionDecl *f) {
    next=0; ids.clear(); edges.clear();
    Object n=base("FunctionDecl",f->getSourceRange());
    n["name"]=f->getNameAsString(); n["decl"]=key(f); n["type"]=type(f->getType());
    n["result"]=type(f->getReturnType()); n["internal"]=f->getStorageClass()==SC_Static;
    n["variadic"]=f->isVariadic();
    Array children;
    for (auto *p:f->parameters()) children.push_back(variable(p));
    children.push_back(node(f->getBody()));
    n["children"]=std::move(children);
    int start=flow(f->getBody(),-1);
    return Object{{"tree",std::move(n)},{"entry",start},{"edges",std::move(edges)}};
  }
};
struct Consumer : ASTConsumer {
  void HandleTranslationUnit(ASTContext &c) override {
    Inventory inv(c);
    Array defs;
    for (auto *d:c.getTranslationUnitDecl()->decls())
      if (auto *f=dyn_cast<FunctionDecl>(d); f && f->doesThisDeclarationHaveABody() &&
          inv.sm.isWrittenInMainFile(inv.sm.getExpansionLoc(f->getLocation())))
        defs.push_back(inv.function(f));
    llvm::outs() << llvm::json::Value(Object{{"definitions",std::move(defs)},{"layouts",std::move(inv.records)}}) << "\n";
  }
};
struct Action : PluginASTAction {
  bool ParseArgs(const CompilerInstance &,const std::vector<std::string>& args) override {return args.empty();}
  std::unique_ptr<ASTConsumer> CreateASTConsumer(CompilerInstance &,llvm::StringRef) override {
    return std::make_unique<Consumer>();
  }
};
FrontendPluginRegistry::Add<Action> registration("typed-inventory","inventory configured C functions");
}
