#include "l1.hpp"
#include "../kernel/kernel.hpp"
#include "clang/AST/ASTContext.h"
#include "clang/AST/Expr.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/SourceManager.h"
#include "clang/Lex/Lexer.h"
#include <array>
#include <map>
#include <set>
#include <cctype>
#include <sstream>

namespace crust::l1 {
using namespace clang;
static const std::string contract = R"wire(l1 1 direct exclusive u64 rank4 i32 root344 align8
requires live root writable stable allocator descriptor ops ctx unique child positive extent cap
requires len <= initialized <= cap R5 same allocator replacement fresh NULL unchanged
requires source live initialized count stable disjoint full root and all child lifetimes no interference
ensures 0 length len+count content original++source initialized length cap monotone
ensures -1 length len content original cap monotone current live child no rollback
)wire";
static const std::string packet = contract + R"wire(layout 0:alloc 16:child 24:len 32:cap width8
0 load len cap checked remaining MAX-len count>remaining 6 1
1 checked end len+count end>cap 2 5
2 cap>MAX/2 6 3
3 checked double cap resize_child 1 2 3 6 7 4 6
4 install 2 1 store cap 17 retire current fresh next transfer prefix min(len,double) R5 original
cut 4 1 carry 4 8 rename 17 5 clear 7 15 16 17 reset facts no loans preserve frame
5 copy_bytes child len count end source exact concat store len end return 0
6 return -1 current
)wire";
bool parse(const std::string &text, Spec &b) {
  std::istringstream input(text);
  std::string tag, line, extra;
  if (!std::getline(input,line)) return false;
  std::istringstream names(line);
  if (!(names>>tag>>b.name>>b.record>>b.allocator>>b.resize>>b.descriptor>>b.child>>b.length>>b.capacity)
      || tag!="bind" || (names>>extra)) return false;
  std::set<std::string> unique;
  for (const auto &id : {b.name,b.record,b.allocator,b.resize,b.descriptor,b.child,b.length,b.capacity})
    if (id.empty() || !unique.insert(id).second || std::isdigit(static_cast<unsigned char>(id[0])) ||
        id.find_first_not_of("abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_")!=std::string::npos)
      return false;
  if (!std::getline(input,line)) return false;
  std::istringstream unit(line);
  if (!(unit>>tag>>b.unit) || tag!="source" || (unit>>extra)) return false;
  for (unsigned i=0;i<4;i++) {
    if (!std::getline(input,line)) return false;
    std::istringstream header(line);
    std::string suffix,digest;
    if (!(header>>tag>>suffix>>digest) || tag!="header" || suffix[0]!='/' || (header>>extra) ||
        !b.headers.emplace(suffix,digest).second) return false;
  }
  return !input.eof() && text.substr(input.tellg())==contract;
}

static std::string source(const Spec &b) {
  const auto length = "res->" + b.length, capacity = "res->" + b.capacity;
  const auto child = "res->" + b.child;
  return "static int " + b.name + "(" + b.record + " *res, const char *data, size_t len) {\n"
         "    if (len > SIZE_MAX - " + length + ") return -1;\n"
         "    while (" + length + " + len > " + capacity + ") {\n"
         "        size_t new_cap;\n"
         "        if (" + capacity + " > SIZE_MAX / 2)\n"
         "            return -1;\n"
         "        new_cap = " + capacity + " * 2;\n"
         "        char *new_buf = " + b.resize + "(res->" + b.descriptor + ", " + child + ",\n"
         "                                   " + capacity + ", new_cap);\n"
         "        if (!new_buf) return -1;\n"
         "        " + child + " = new_buf;\n"
         "        " + capacity + " = new_cap;\n"
         "    }\n"
         "    memcpy(" + child + " + " + length + ", data, len);\n"
         "    " + length + " += len;\n"
         "    return 0;\n}";
}

// First pass lowers exactly one lexical form. Macro expansions and
// declaration identities must also pass the separate semantic traversal.
std::string lower(ASTContext &ctx, const std::string &name, const std::string &spec) {
  Spec b;
  if (!parse(spec,b) || name != b.name) return {};
  for (auto *d : ctx.getTranslationUnitDecl()->decls()) {
    const auto *f = dyn_cast<FunctionDecl>(d);
    if (!f || f->getName() != name || !f->doesThisDeclarationHaveABody()) continue;
    auto text = Lexer::getSourceText(CharSourceRange::getTokenRange(f->getSourceRange()),
                                     ctx.getSourceManager(),ctx.getLangOpts());
    if (text == source(b)) return packet;
  }
  return {};
}

// A typed term for independent configured correspondence. The closed
// grammar has no implicit conversions except the ones checked here.
struct Terms {
  ASTContext &ctx;
  const RecordDecl *record;
  std::map<std::string,const ValueDecl *> vars;
  const FunctionDecl *resize;
  std::string term(const Stmt *s) {
    if (!s) return "?";
    if (const auto *d = dyn_cast<DeclStmt>(s)) {
      if (!d->isSingleDecl()) return "?";
      const auto *v = dyn_cast<VarDecl>(d->getSingleDecl());
      if (!v || v->hasAttrs() || v->getStorageClass()!=SC_None ||
          !vars.emplace(v->getNameAsString(),v).second) return "?";
      auto id = v->getNameAsString();
      if (id=="new_cap" && ctx.hasSameType(v->getType(),ctx.getSizeType()) && !v->hasInit()) return "decl_cap";
      if (id=="new_buf" && ctx.hasSameType(v->getType(),ctx.getPointerType(ctx.CharTy)) && v->hasInit())
        return "decl_buf(" + term(v->getInit()) + ")";
      return "?";
    }
    if (const auto *d = dyn_cast<DeclRefExpr>(s)) {
      auto id = d->getDecl()->getNameAsString();
      if (const auto *f = dyn_cast<FunctionDecl>(d->getDecl())) {
        if (f==resize || (f->getBuiltinID() && (id=="__builtin___memcpy_chk" || id=="__builtin_object_size")))
          return f==resize ? "resize" : id;
      } else if (vars.count(id) && vars.at(id)==d->getDecl()) return id;
      return "?";
    }
    if (const auto *m = dyn_cast<MemberExpr>(s)) {
      auto *f = dyn_cast<FieldDecl>(m->getMemberDecl());
      if (!f || f->getParent()!=record || !m->isArrow() || term(m->getBase())!="read(res)") return "?";
      switch (f->getFieldIndex()) {
        case 0: return "descriptor";
        case 2: return "child";
        case 3: return "length";
        case 4: return "capacity";
        default: return "?";
      }
    }
    if (const auto *i = dyn_cast<IntegerLiteral>(s)) {
      if (!ctx.hasSameType(i->getType(),i->getValue().isAllOnes()?ctx.getSizeType():ctx.IntTy)) return "?";
      return std::to_string(i->getValue().getLimitedValue());
    }
    std::string op;
    if (const auto *c = dyn_cast<ImplicitCastExpr>(s)) {
      switch (c->getCastKind()) {
      case CK_LValueToRValue: op="read"; break;
      case CK_IntegralCast: if (!ctx.hasSameType(c->getType(),ctx.getSizeType())) return "?"; op="word"; break;
      case CK_BitCast:
        if (!c->getType()->isPointerType()) return "?";
        op="ptr"; break;
      case CK_FunctionToPointerDecay: case CK_BuiltinFnToFnPtr: op="fn"; break;
      default: return "?";
      }
    } else if (const auto *b = dyn_cast<BinaryOperator>(s)) {
      op=b->getOpcodeStr().str();
      if (const auto *a = dyn_cast<CompoundAssignOperator>(b))
        if (!ctx.hasSameType(a->getComputationLHSType(),ctx.getSizeType()) ||
            !ctx.hasSameType(a->getComputationResultType(),ctx.getSizeType())) return "?";
    } else if (const auto *u = dyn_cast<UnaryOperator>(s)) op=UnaryOperator::getOpcodeStr(u->getOpcode()).str();
    else if (isa<CallExpr>(s)) op="call";
    else if (isa<CompoundStmt>(s)) op="block";
    else if (isa<ReturnStmt>(s)) op="return";
    else if (isa<IfStmt>(s)) op="if";
    else if (isa<WhileStmt>(s)) op="while";
    else return "?";
    std::string out=op+"(";
    bool first=true;
    for (auto *part : s->children()) {
      if (!first) out+=",";
      first=false;
      out+=term(part);
    }
    return out+")";
  }
};

bool corresponds(ASTContext &ctx, const std::string &name, const std::string &wire, const Spec &b) {
  if (wire!=packet || name!=b.name || ctx.getCharWidth()!=8 || ctx.getTypeSize(ctx.IntTy)!=32 ||
      !ctx.hasSameType(ctx.getSizeType(),ctx.UnsignedLongTy) || ctx.getTypeSize(ctx.getSizeType())!=64 ||
      ctx.getTypeSize(ctx.VoidPtrTy)!=64) return false;
  const FunctionDecl *fn=nullptr,*allocator=nullptr;
  const RecordDecl *record=nullptr;
  for (const auto *d : ctx.getTranslationUnitDecl()->decls()) {
    if (const auto *f=dyn_cast<FunctionDecl>(d)) {
      if (f->getName()==name) { if (fn) return false; fn=f; }
      if (f->getName()==b.resize) { if (allocator) return false; allocator=f; }
    }
    if (const auto *r=dyn_cast<RecordDecl>(d); r && r->getName()==b.record && r->isCompleteDefinition()) {
      if (record) return false;
      record=r;
    }
  }
  if (!fn || !record || !allocator || !fn->doesThisDeclarationHaveABody() ||
      !ctx.getSourceManager().isWrittenInMainFile(fn->getLocation()) ||
      fn->getStorageClass()!=SC_Static || fn->hasAttrs() || fn->isVariadic() ||
      fn->getNumParams()!=3 || !ctx.hasSameType(fn->getReturnType(),ctx.IntTy) ||
      allocator->hasBody() || allocator->hasAttrs() || allocator->getStorageClass()!=SC_None ||
      allocator->getType().getAsString()!="void *("+b.allocator+" *, void *, size_t, size_t)") return false;
  auto &layout=ctx.getASTRecordLayout(record);
  const unsigned offsets[]={0,8,16,24,32,40,44,48,56,64,72,80,88,96,104,112,116,120,128,
                           232,240,248,252,256,264,272,280,288,296,304,312,320,328,336};
  if (layout.getSize().getQuantity()!=344 || layout.getAlignment().getQuantity()!=8 ||
      layout.getFieldCount()!=std::size(offsets)) return false;
  for (auto *f : record->fields()) {
    unsigned i=f->getFieldIndex();
    if (f->isBitField() || layout.getFieldOffset(i)!=8*offsets[i] ||
        ctx.getTypeSize(f->getType()) > 8*((i+1<std::size(offsets)?offsets[i+1]:344)-offsets[i])) return false;
    const std::string names[]={b.descriptor,"",b.child,b.length,b.capacity};
    if (i<5 && i!=1 && f->getName()!=names[i]) return false;
    if (i==0 && f->getType().getAsString()!=b.allocator+" *") return false;
    if (i==2 && !ctx.hasSameType(f->getType(),ctx.getPointerType(ctx.CharTy))) return false;
    if ((i==3 || i==4) && !ctx.hasSameType(f->getType(),ctx.getSizeType())) return false;
  }
  Terms terms{ctx,record,{},allocator};
  const char *ids[]={"res","data","len"};
  QualType types[]={ctx.getPointerType(ctx.getCanonicalTagType(record)),ctx.getPointerType(ctx.CharTy.withConst()),ctx.getSizeType()};
  for (unsigned i=0;i<3;i++) {
    auto *v=fn->getParamDecl(i);
    if (v->hasAttrs() || v->getName()!=ids[i] || !ctx.hasSameType(v->getType(),types[i])) return false;
    terms.vars[ids[i]]=v;
  }
  return terms.term(fn->getBody())==
    "block(if(>(read(len),-(18446744073709551615,read(length))),return(-(1))),"
    "while(>(+(read(length),read(len)),read(capacity)),block(decl_cap,"
    "if(>(read(capacity),/(18446744073709551615,word(2))),return(-(1))),"
    "=(new_cap,*(read(capacity),word(2))),"
    "decl_buf(ptr(call(fn(resize),read(descriptor),ptr(read(child)),read(capacity),read(new_cap)))),"
    "if(!(read(new_buf)),return(-(1))),=(child,read(new_buf)),=(capacity,read(new_cap)))),"
    "call(fn(__builtin___memcpy_chk),ptr(+(read(child),read(length))),ptr(read(data)),read(len),"
    "call(fn(__builtin_object_size),ptr(+(read(child),read(length))),0)),"
    "+=(length,read(len)),return(0))";
}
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

// Abstract roles are relative to the current head, never addresses.
// A fresh head has no pending replacement or retained result symbol.
enum class Role { vacant, current, replacement };
struct Boundary {
  std::array<Role,3> owners{Role::vacant,Role::current,Role::vacant};
  unsigned capacity=5, requested=5, prefix=4;
  bool pending=false, retired=false;
  std::array<bool,19> scratch{};
};

static bool resourceCut(const std::string &wire) {
  std::istringstream input(wire);
  std::string line;
  for (int i=0;i<10;i++) if (!std::getline(input,line)) return false;
  auto word=[&](const char *expected) {
    std::string got;
    return (input>>got) && got==expected;
  };
  auto words=[&](const char *expected) {
    std::istringstream list(expected);
    std::string token;
    while (list>>token) if (!word(token.c_str())) return false;
    return true;
  };
  Boundary head;
  unsigned child,tmp,descriptor,oldCap,newCap;
  if (!words("3 checked double cap resize_child") ||
      !(input>>child>>tmp>>descriptor>>oldCap>>newCap) ||
      child!=1 || tmp!=2 || descriptor!=3 || oldCap!=6 || newCap!=7 || !words("4 6")) return false;
  // Head comparison and guarded multiplication define exactly these
  // scratch slots. Failure has no installation and retires no lifetime.
  Boundary failed=head;
  for (unsigned slot : {15u,16u,newCap,17u}) failed.scratch.at(slot)=true;
  if (failed.owners[child]!=Role::current || failed.owners[tmp]!=Role::vacant ||
      failed.capacity!=failed.requested || failed.pending || failed.retired) return false;
  Boundary next=failed;
  next.pending=true;
  next.retired=true;
  next.owners[child]=Role::vacant;
  next.owners[tmp]=Role::replacement;
  next.requested=17;
  unsigned from,to,value;
  if (!words("4 install") || !(input>>from>>to) || from!=tmp || to!=child ||
      !words("store cap") || !(input>>value) || value!=next.requested ||
      !next.scratch.at(value) || !words("retire current fresh next transfer prefix min(len,double) R5 original"))
    return false;
  std::swap(next.owners[from],next.owners[to]);
  next.capacity=value;
  next.pending=false;
  unsigned length,count,product,rename;
  if (!words("cut 4 1 carry") || !(input>>length>>count) || length!=next.prefix || count!=8 ||
      !word("rename") || !(input>>product>>rename) || product!=next.capacity || rename!=head.capacity ||
      !next.retired || next.pending || next.owners[child]!=Role::replacement ||
      next.owners[tmp]!=Role::vacant || !word("clear")) return false;
  for (int i=0;i<4;i++) {
    unsigned slot;
    if (!(input>>slot) || slot>=next.scratch.size() || !next.scratch[slot]) return false;
    next.scratch[slot]=false;
  }
  // Reopen by changing the interpretation of the current role. No
  // reference to the former child or to a prior arithmetic row escapes.
  if (next.scratch!=head.scratch || !words("reset facts no loans preserve frame")) return false;
  return words("5 copy_bytes child len count end source exact concat store len end return 0") &&
         words("6 return -1 current");
}

// Canonical decoding fixes the operation sequence and both resize
// successors. Columns are L, C, N, END, DOUBLE and REMAINING.
bool check(const std::string &wire) {
  if (wire != packet || !resourceCut(wire)) return false;
  constexpr __int128_t m=static_cast<__int128_t>(UINT64_MAX);
  const Rows head{{0,-1},{1,0,-1},{0,0,0,-1},{0,1,-1},{-m,0,1},{-m,0,0,1}};
  if (!entails(head,Row{-m,1})) return false;
  Rows fits=head;
  fits.push_back(Row{-m,1,0,0,0,0,1});
  fits.push_back(Row{m,-1,0,0,0,0,-1});
  fits.push_back(Row{0,0,0,1,0,0,-1});
  if (!entails(fits,Row{-m,1,0,1})) return false;
  fits.push_back(Row{0,1,0,1,-1});
  fits.push_back(Row{0,-1,0,-1,1});
  Rows exit=fits;
  exit.push_back(Row{0,0,-1,0,1});
  if (!entails(exit,Row{0,1,-1,1}) || !entails(exit,Row{0,1,0,0,-1})) return false;
  Rows growth=fits;
  growth.push_back(Row{1,0,1,0,-1});
  growth.push_back(Row{-INT64_MAX,0,1});
  if (!entails(growth,Row{-m,0,2})) return false;
  growth.push_back(Row{0,0,2,0,0,-1});
  growth.push_back(Row{0,0,-2,0,0,1});
  if (!entails(growth,Row{1,0,1,0,0,-1})) return false;
  // Re-establish every head condition under substitution C := DOUBLE,
  // then forget all transient definitions. NULL uses the untouched head.
  for (auto r : head) {
    r[5]=r[2]; r[2]=0;
    if (!entails(growth,r)) return false;
  }
  return true;
}
} // namespace crust::l1
