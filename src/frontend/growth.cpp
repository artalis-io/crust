#include "components.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include <algorithm>
#include <cctype>
#include <vector>

namespace crust::components {
using namespace clang;
static Contract projected(const Contract& b) {
  Contract reader;
  reader.function=b.query;
  reader.record=b.configRecord;
  reader.member=b.member;
  reader.mode="shared";
  reader.type="u64";
  reader.fallback=b.fallback;
  return reader;
}

static const std::string header=R"(loan2 exclusive u64 rank4 i32 root576 align8 config0 child216 len224 cap232 allocator456
requires live aligned exclusive stable separate descriptor ops ctx unique optional empty-zero live-nonnegative initialized-prefix R5
project initialized-pointer live aligned stable compatible shared initialized u64
)";
static const std::string operations=R"(checked remaining MAX-len additional>remaining fail
checked needed len+additional needed>query fail needed<=cap unchanged
cap? unsigned-double-mod64 :4096 raise needed clamp query reread request>MAX/2 fail
null? acquire 2 3 7 :resize 1 2 3 11 7 failure unchanged -1
success exclusive 2 put 0 0 2 1 store 0 2 6 finish
return 0 current monotone enough length same prefix R5 frame no-export
)";

// First pass binds the lexical operation order using local role names.
// The independent pass checks the expanded typed tree and all declarations.
std::string lowerGrowth(ASTContext& ctx,const Contract& b) {
  auto provider=lower(ctx,projected(b));
  if (provider.empty()) return {};
  for (auto *decl : ctx.getTranslationUnitDecl()->decls()) {
    auto *f=dyn_cast<FunctionDecl>(decl);
    if (!f || f->getName()!=b.function || f->param_size()!=2 || !f->doesThisDeclarationHaveABody()) continue;
    auto *body=dyn_cast<CompoundStmt>(f->getBody());
    if (!body || body->size()!=5) return {};
    auto *branch=dyn_cast<IfStmt>(body->body_begin()[3]);
    auto *block=branch ? dyn_cast<CompoundStmt>(branch->getThen()) : nullptr;
    if (!block || block->size()!=8) return {};
    auto local=[](const Stmt* s) {
      auto *d=dyn_cast<DeclStmt>(s);
      auto *v=d && d->isSingleDecl() ? dyn_cast<VarDecl>(d->getSingleDecl()) : nullptr;
      return v ? v->getNameAsString() : std::string();
    };
    auto r=f->getParamDecl(0)->getNameAsString()+"->",a=f->getParamDecl(1)->getNameAsString();
    auto n=local(body->body_begin()[1]),d=local(block->body_begin()[0]),t=local(block->body_begin()[4]);
    if (a.empty() || n.empty() || d.empty() || t.empty()) return {};
    auto cap=r+b.capacity,len=r+b.length,child=r+b.child,query=b.query+"("+r+b.config+")";
    auto expected="{if("+a+">SIZE_MAX-"+len+")return-1;size_t"+n+"="+len+"+"+a+
      ";if("+n+">"+query+")return-1;if("+n+">"+cap+"){size_t"+d+"="+cap+"?"+cap+
      "*2:4096;if("+d+"<"+n+")"+d+"="+n+";if("+d+">"+query+")"+d+"="+query+
      ";if("+d+">SIZE_MAX/2)return-1;char*"+t+"="+b.resize+"("+r+b.descriptor+","+child+
      ","+cap+","+d+");if(!"+t+")return-1;"+child+"="+t+";"+cap+"="+d+";}return0;}";
    auto text=Lexer::getSourceText(CharSourceRange::getTokenRange(body->getSourceRange()),
                                   ctx.getSourceManager(),ctx.getLangOpts());
    std::string compact;
    while (!text.empty()) {
      if (text.starts_with("/*")) {
        auto end=text.find("*/");
        if (end==llvm::StringRef::npos) return {};
        text=text.drop_front(end+2);
      } else {
        if (!std::isspace(static_cast<unsigned char>(text.front()))) compact+=text.front();
        text=text.drop_front();
      }
    }
    if (compact==expected) return header+provider+operations;
  }
  return {};
}

namespace {
struct Expanded {
  ASTContext& ctx;
  const RecordDecl *record;
  std::map<const ValueDecl*,std::string> names;
  unsigned locals=0;
  std::string visit(const Stmt *s) {
    if (!s) return "?";
    if (auto *d=dyn_cast<DeclStmt>(s)) {
      auto *v=d->isSingleDecl() ? dyn_cast<VarDecl>(d->getSingleDecl()) : nullptr;
      if (!v || !v->hasInit() || v->hasAttrs() || v->getStorageClass()!=SC_None ||
          v->getTLSKind()!=VarDecl::TLS_None || locals>=3 ||
          !ctx.hasSameType(v->getType(),locals==2 ? ctx.getPointerType(ctx.CharTy) : ctx.getSizeType())) return "?";
      std::string role=locals==0 ? "n" : locals==1 ? "d" : "t";
      ++locals;
      auto value=visit(v->getInit());
      names.emplace(v,role);
      return role+"("+value+")";
    }
    if (auto *d=dyn_cast<DeclRefExpr>(s)) {
      auto it=names.find(d->getDecl());
      return it==names.end() ? "?" : it->second;
    }
    if (auto *m=dyn_cast<MemberExpr>(s)) {
      auto *f=dyn_cast<FieldDecl>(m->getMemberDecl());
      if (!f || !m->isArrow() || f->getParent()!=record || visit(m->getBase())!="read(root)") return "?";
      return "m"+std::to_string(f->getFieldIndex());
    }
    if (auto *i=dyn_cast<IntegerLiteral>(s)) {
      if (i->getValue().getBitWidth()>64 ||
          !ctx.hasSameType(i->getType(),i->getValue().isAllOnes()?ctx.getSizeType():ctx.IntTy)) return "?";
      return std::to_string(i->getValue().getZExtValue());
    }
    std::string op;
    if (auto *c=dyn_cast<ImplicitCastExpr>(s)) {
      switch (c->getCastKind()) {
      case CK_LValueToRValue: op="read"; break;
      case CK_FunctionToPointerDecay: op="fn"; break;
      case CK_NoOp: op="qualify"; break;
      case CK_BitCast:
        if (ctx.hasSameType(c->getType(),ctx.VoidPtrTy)) op="void";
        else if (ctx.hasSameType(c->getType(),ctx.getPointerType(ctx.CharTy))) op="char";
        else return "?";
        break;
      case CK_IntegralCast:
        if (!ctx.hasSameType(c->getType(),ctx.getSizeType())) return "?";
        op="word"; break;
      default:return "?";
      }
    } else if (auto *b=dyn_cast<BinaryOperator>(s)) {
      op=b->getOpcodeStr().str();
      if (!ctx.hasSameType(b->getType(),b->isComparisonOp()?ctx.IntTy:ctx.getSizeType()) &&
          !(b->getOpcode()==BO_Assign && ctx.hasSameType(b->getType(),ctx.getPointerType(ctx.CharTy)))) return "?";
    } else if (auto *u=dyn_cast<UnaryOperator>(s)) {
      if (!ctx.hasSameType(u->getType(),ctx.IntTy)) return "?";
      op=UnaryOperator::getOpcodeStr(u->getOpcode()).str();
    } else if (auto *c=dyn_cast<ConditionalOperator>(s)) {
      if (!ctx.hasSameType(c->getType(),ctx.getSizeType())) return "?";
      op="select";
    } else if (isa<CallExpr>(s)) op="call";
    else if (isa<CompoundStmt>(s)) op="block";
    else if (isa<IfStmt>(s)) op="if";
    else if (isa<ReturnStmt>(s)) op="return";
    else return "?";
    std::string out=op+"(";
    for (auto *part : s->children()) {
      if (out.back()!='(') out+=",";
      out+=visit(part);
    }
    return out+")";
  }
};
}

bool matchGrowth(ASTContext& ctx,const Contract& b,const std::string& graph) {
  if (graph.compare(0,header.size(),header)!=0 || graph.size()<header.size()+operations.size() ||
      graph.compare(graph.size()-operations.size(),operations.size(),operations)!=0 ||
      !corresponds(ctx,projected(b),graph.substr(header.size(),graph.size()-header.size()-operations.size())) ||
      ctx.getTypeSize(ctx.VoidPtrTy)!=64) return false;
  const FunctionDecl *f=nullptr,*q=nullptr,*a=nullptr;
  for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
    auto *fn=dyn_cast<FunctionDecl>(d);
    if (!fn) continue;
    if (fn->getName()==b.function) { if (f) return false; f=fn; }
    if (fn->getName()==b.query) { if (q) return false; q=fn; }
    if (fn->getName()==b.resize) { if (a) return false; a=fn; }
  }
  if (!f || !q || !a || f->hasAttrs() || !f->doesThisDeclarationHaveABody() ||
      !ctx.getSourceManager().isWrittenInMainFile(f->getLocation()) ||
      f->getStorageClass()!=SC_Static || f->isVariadic() || f->param_size()!=2 ||
      !ctx.hasSameType(f->getReturnType(),ctx.IntTy) || !f->getType()->isFunctionProtoType() ||
      f->getParamDecl(0)->hasAttrs() || f->getParamDecl(1)->hasAttrs() ||
      !ctx.hasSameType(f->getParamDecl(1)->getOriginalType(),ctx.getSizeType()) ||
      a->hasBody() || a->hasAttrs() || a->getStorageClass()!=SC_None ||
      a->getType().getAsString()!="void *("+b.allocator+" *, void *, size_t, size_t)") return false;
  auto loc=a->getLocation();
  if (loc.isMacroID() || ctx.getSourceManager().isWrittenInMainFile(loc)) return false;
  auto path=ctx.getSourceManager().getFilename(loc);
  if (std::count_if(b.headers.begin(),b.headers.end(),[&](const auto& pin) {
        return path.ends_with("/"+pin.first);
      })!=1) return false;
  auto orig=f->getParamDecl(0)->getOriginalType();
  if (!orig->isPointerType() || orig.hasQualifiers() || orig->getPointeeType().hasQualifiers()) return false;
  auto *rd=orig->getPointeeType()->getAsRecordDecl();
  if (!rd || !(rd=rd->getDefinition()) || !rd->isStruct() || rd->hasAttrs() ||
      rd->getName()!=b.record || rd->hasFlexibleArrayMember()) return false;
  const auto& layout=ctx.getASTRecordLayout(rd);
  const std::vector<unsigned> offsets{0,8,80,208,216,224,232,240,244,248,252,256,264,272,276,280,288,296,304,432,440,448,456,464,568};
  if (layout.getSize().getQuantity()!=576 || layout.getAlignment().getQuantity()!=8 ||
      layout.getFieldCount()!=offsets.size()) return false;
  for (auto *field : rd->fields()) {
    unsigned i=field->getFieldIndex();
    auto t=field->getType();
    if (field->hasAttrs() || !field->getIdentifier() || field->isBitField() ||
        layout.getFieldOffset(i)!=offsets.at(i)*8) return false;
    if (i==0 && (field->getName()!=b.config || !t->isPointerType() || t.hasQualifiers() ||
        t->getPointeeType().hasQualifiers() || !ctx.hasSameType(t->getPointeeType(),
        q->getParamDecl(0)->getType()->getPointeeType().getUnqualifiedType()))) return false;
    if (i==4 && (field->getName()!=b.child || !ctx.hasSameType(t,ctx.getPointerType(ctx.CharTy)))) return false;
    if ((i==5 || i==6) && (field->getName()!=(i==5?b.length:b.capacity) ||
        !ctx.hasSameType(t,ctx.getSizeType()))) return false;
    if (i==22 && (field->getName()!=b.descriptor || !ctx.hasSameType(t,a->getParamDecl(0)->getType()))) return false;
  }
  Expanded tree{ctx,rd,{{f->getParamDecl(0),"root"},{f->getParamDecl(1),"a"},{q,"query"},{a,"resize"}}};
  const std::string call="call(fn(query),qualify(read(m0)))";
  const std::string fail="return(-(1))";
  const std::string expected="block(if(>(read(a),-(18446744073709551615,read(m5))),"+fail+
    "),n(+(read(m5),read(a))),if(>(read(n),"+call+"),"+fail+
    "),if(>(read(n),read(m6)),block(d(select(read(m6),*(read(m6),word(2)),word(4096))),"
    "if(<(read(d),read(n)),=(d,read(n))),if(>(read(d),"+call+"),=(d,"+call+
    ")),if(>(read(d),/(18446744073709551615,word(2))),"+fail+
    "),t(char(call(fn(resize),read(m22),void(read(m4)),read(m6),read(d)))),if(!(read(t)),"+
    fail+"),=(m4,read(t)),=(m6,read(d)))),return(0))";
  return tree.visit(f->getBody())==expected;
}
}
