// Descriptor for the cross-unit flat integer record interface. Local IDs are
// consumed only alongside the AST from this same CompilerInstance.
#pragma once
#include "clang/AST/ASTContext.h"
#include "clang/AST/Decl.h"
#include "clang/AST/RecordLayout.h"
#include "clang/Basic/TargetInfo.h"
#include "llvm/ADT/StringExtras.h"
#include "llvm/Support/JSON.h"

namespace crust::admission {
inline std::optional<llvm::json::Object> linkInterface(clang::ASTContext &ctx,
                                                       const clang::FunctionDecl *fn) {
  using namespace clang;
  const auto *proto = fn->getType()->getAs<FunctionProtoType>();
  if (!proto || proto->getCallConv() != CC_C || fn->isVariadic() || fn->hasAttrs() ||
      fn->getPreviousDecl() || fn->getMostRecentDecl() != fn || fn->isInlineSpecified() ||
      fn->getFormalLinkage() != Linkage::External || !fn->getDeclContext()->isTranslationUnit() ||
      !ctx.hasSameType(fn->getReturnType(),ctx.IntTy)) return {};
  auto id = [](const void *p) { return "0x" + llvm::utohexstr(reinterpret_cast<uintptr_t>(p),true); };
  llvm::json::Array params, fields;
  const RecordDecl *record = nullptr;
  for (auto *param : fn->parameters()) {
    auto t = param->getOriginalType().getCanonicalType();
    if (param->hasAttrs() || t.hasQualifiers()) return {};
    if (ctx.hasSameType(t,ctx.IntTy)) { params.push_back("int"); continue; }
    if (!t->isPointerType() || record) return {};
    auto pointee = t->getPointeeType();
    if (pointee.getQualifiers() != ctx.IntTy.withConst().getQualifiers()) return {};
    record = pointee->getAsRecordDecl();
    if (!record || !record->isStruct() || !record->getIdentifier() ||
        !record->getDeclContext()->isTranslationUnit()) return {};
    params.push_back("pointer-to-const-record");
  }
  if (!record || !(record = record->getDefinition()) || record->hasAttrs() ||
      record->decls_empty() || record->hasFlexibleArrayMember()) return {};
  const auto &layout = ctx.getASTRecordLayout(record);
  const auto bits = static_cast<int64_t>(ctx.getTypeSize(ctx.IntTy));
  const auto alignment = static_cast<int64_t>(ctx.getTypeAlign(ctx.IntTy));
  for (auto *decl : record->decls()) {
    const auto *f = dyn_cast<FieldDecl>(decl);
    if (!f || !f->getIdentifier() || f->isBitField() || f->hasAttrs() ||
        !ctx.hasSameType(f->getType(),ctx.IntTy) || ctx.getTypeAlign(f->getType()) != alignment)
      return {};
    fields.push_back(llvm::json::Object{{"declaration",id(f)},{"name",f->getNameAsString()},
      {"type","int"},{"offset",static_cast<int64_t>(ctx.getFieldOffset(f))},{"width",bits}});
  }
  const auto &target = ctx.getTargetInfo();
  return llvm::json::Object{{"function",fn->getNameAsString()},{"declaration",id(fn)},
    {"definition",fn->doesThisDeclarationHaveABody()},{"parameters",std::move(params)},
    {"result","int"},{"calling_convention","C"},{"record",record->getNameAsString()},
    {"record_declaration",id(record)},{"fields",std::move(fields)},{"int_width",bits},
    {"int_alignment",alignment},{"record_width",ctx.toBits(layout.getSize())},
    {"record_alignment",ctx.toBits(layout.getAlignment())},{"target",target.getTriple().str()},
    {"abi",target.getABI().str()},{"data_layout",target.getDataLayoutString()}};
}
}
