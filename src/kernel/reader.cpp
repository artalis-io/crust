#include "reader.hpp"
#include "scalar_cfg.hpp"
#include <charconv>
#include <istream>
#include <iterator>
#include <sstream>
#include <string_view>

namespace crust {
namespace {
template<typename UInt>
bool number(std::string_view word, UInt &value) {
  if (word.empty())
    return false;
  auto end = word.data() + word.size();
  auto result = std::from_chars(word.data(), end, value);
  return result.ec == std::errc{} && result.ptr == end;
}
} // namespace
Result parse(std::istream &stream, Program &output) {
  Program parsed;
  bool header = false;
  bool terminated = true;
  unsigned line = 0;
  size_t bytes = 0;
  auto bad = [&] {
    return Result{"CR900", "malformed or oversized textual IR", line};
  };
  while (stream.peek() != std::istream::traits_type::eof()) {
    std::string row;
    ++line;
    for (int c;
         (c = stream.get()) != std::istream::traits_type::eof() && c != '\n';) {
      if (row.size() == 4096 || ++bytes > 1048576)
        return bad();
      row.push_back(static_cast<char>(c));
    }
    std::istringstream fields(row);
    std::vector<std::string> w;
    for (std::string word; fields >> word;)
      w.push_back(word);
    if (w.empty())
      return bad();
    if (!header) {
      if (w != std::vector<std::string>{"crust-ir", "1"})
        return bad();
      header = true;
      continue;
    }
    unsigned index = 0;
    if (w[0] == "scalar_target" || w[0] == "scalar_term" || w[0] == "scalar_field" || w[0] == "scalar_extent" || w[0] == "scalar_result" || w[0] == "scalar_value") {
      if (!scalarDeclaration(parsed, w)) return bad();
    } else if (w[0] == "size_bits" || w[0] == "extent_literal" || w[0] == "view_range") {
      if (!parsed.slots.empty() || !parsed.blocks.empty()) return bad();
      if (w[0] == "size_bits") {
        if (w.size() != 2 || parsed.sizeBits || !number(w[1], parsed.sizeBits) ||
            (parsed.sizeBits != 32 && parsed.sizeBits != 64)) return bad();
      } else if (w[0] == "extent_literal") {
        ExtentLiteral literal{};
        if (w.size() != 3 || parsed.literals.size() >= 128 ||
            !number(w[1], literal.symbol) || !number(w[2], literal.bytes)) return bad();
        parsed.literals.push_back(literal);
      } else {
        ViewRange range{};
        if (w.size() != 5 || parsed.ranges.size() >= 128 || !number(w[1], range.view) ||
            !number(w[2], range.offset) || !number(w[3], range.length) ||
            (w[4] != "shared" && w[4] != "exclusive")) return bad();
        range.exclusive = w[4] == "exclusive";
        parsed.ranges.push_back(range);
      }
    } else if (w[0] == "prefix_result") {
      PrefixResult claim{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 ||
          !number(w[1], claim.owner) || !number(w[2], claim.symbol) || !number(w[3], claim.bytes) ||
          parsed.prefixes.size() >= 128) return bad();
      parsed.prefixes.push_back(claim);
    } else if (w[0] == "extent_relation") {
      ExtentRelation r{};
      if (!parsed.aggregate || !parsed.slots.empty() || !parsed.blocks.empty() || w.size() != 4 ||
          !number(w[1], r.field) || !number(w[2], r.metadata) || !number(w[3], r.symbol) ||
          parsed.aggregate->extents.size() >= 128) return bad();
      parsed.aggregate->extents.push_back(r);
    } else if (w[0] == "aggregate_result" || w[0] == "aggregate_mut" || w[0] == "aggregate_drop") {
      AggregateResult result;
      if (w.size() < 4 || parsed.aggregate || !parsed.interfaceLayout.empty() ||
          !parsed.blocks.empty() || !parsed.slots.empty() || !number(w[1], result.root))
        return bad();
      if (w[2] != "default") {
        if (!number(w[2], index)) return bad();
        result.allocator = index;
      }
      for (size_t n = 3; n < w.size(); ++n) {
        if (!number(w[n], index)) return bad();
        result.fields.push_back(index);
      }
      if (w[0] == "aggregate_mut") result.mode = PackageMode::Mutate;
      if (w[0] == "aggregate_drop") result.mode = PackageMode::Consume;
      parsed.aggregate = std::move(result);
    } else if (w[0] == "first_member") {
      if (!parsed.aggregate || parsed.firstMember || !parsed.slots.empty() || !parsed.blocks.empty() ||
          w.size() != 5 || w[4] != "0") return bad();
      parsed.firstMember = FirstMember{w[1], w[2], w[3]};
    } else if (w[0] == "interface_result") {
      if (w.size() != 4 || parsed.aggregate || !parsed.blocks.empty() || !parsed.slots.empty() ||
          !parsed.interfaceLayout.empty()) return bad();
      parsed.interfaceLayout = w[1];
      parsed.interfaceMember = w[2];
      parsed.interfaceType = w[3];
    } else if (w[0] == "slot") {
      if (!parsed.blocks.empty() || w.size() != 3 || !number(w[1], index) ||
          index != parsed.slots.size() || index >= 128 ||
          (w[2] != "owner" && w[2] != "loan" && w[2] != "region" &&
           w[2] != "child" && w[2] != "allocator" && w[2] != "symbol" && w[2] != "extent" && w[2] != "view"))
        return bad();
      parsed.slots.push_back({w[1], w[2] == "owner"    ? Kind::Owner
                                    : w[2] == "loan"   ? Kind::Loan
                                    : w[2] == "region" ? Kind::Region
                                                       : w[2] == "child" ? Kind::Child : w[2] == "symbol" ? Kind::Symbol : w[2] == "extent" ? Kind::Extent : w[2] == "view" ? Kind::View : Kind::Allocator});
    } else if (w[0] == "block") {
      if (!terminated || w.size() != 2 || !number(w[1], index) ||
          index != parsed.blocks.size() || index >= 8192)
        return bad();
      parsed.blocks.emplace_back();
      terminated = false;
    } else if (terminated) {
      return bad();
    } else if (w[0] == "unreachable") {
      if (!parsed.scalars || w.size()!=1 || !parsed.blocks.back().instructions.empty()) return bad();
      parsed.blocks.back().unreachable=true;
      terminated=true;
    } else if (w[0] == "scalar_branch") {
      if (!parsed.scalars || w.size() != 7) return bad();
      ScalarBranch b{w[1],0,0,0,0,w[6]};
      if (!number(w[2],b.left) || !number(w[3],b.right) || !number(w[4],b.yes) ||
          !number(w[5],b.no) || !validScalarBranch(*parsed.scalars,b)) return bad();
      auto& block = parsed.blocks.back();
      if (b.mask != "false") block.successors.push_back(b.yes);
      if (b.mask != "true") block.successors.push_back(b.no);
      block.scalarBranch = std::move(b);
      terminated = true;
    } else if (w[0] == "try_replace") {
      auto& block = parsed.blocks.back();
      unsigned yes, no;
      const unsigned loc = parsed.scalars ? 6 : 5;
      if (w.size() != loc+3 || !number(w[1], block.slot) || !number(w[2], block.destination) ||
          !number(w[3], block.allocator) || !number(w[4], block.extent) || w[loc].front() != '@' ||
          !number(std::string_view(w[loc]).substr(1), block.line) || !number(w[loc+1], yes) || !number(w[loc+2], no))
        return bad();
      if (parsed.scalars) {
        unsigned id;
        if (!number(w[5], id)) return bad();
        block.byteTerm = id;
      }
      block.guard = Guard::Replace;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "init_bytes" || w[0] == "scalar_eval") {
      Instruction i{w[0] == "init_bytes" ? Op::InitBytes : Op::ScalarEval, 0};
      if (w.size() != 3 || !number(w[1], i.a) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "view_bind" || w[0] == "view_park" || w[0] == "view_resume") {
      Instruction i{w[0] == "view_bind" ? Op::ViewBind : w[0] == "view_park" ? Op::ViewPark : Op::ViewResume, 0};
      if (w.size() != (i.op == Op::ViewBind ? 4u : 3u) || !number(w[1], i.a) ||
          (i.op == Op::ViewBind && !number(w[2], i.b)) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "extent_set" || w[0] == "scalar_store" || w[0] == "scalar_load") {
      Instruction i{w[0] == "extent_set" ? Op::ExtentSet : w[0] == "scalar_store" ? Op::ScalarStore : Op::ScalarLoad, 0};
      if (w.size() != 4 || !number(w[1], i.a) || !number(w[2], i.b) || w[3].front() != '@' ||
          !number(std::string_view(w[3]).substr(1), i.line)) return bad();
      parsed.blocks.back().instructions.push_back(i);
    } else if (w[0] == "try_alloc" || w[0] == "try_alloc_with" || w[0] == "try_alloc_sized" || w[0] == "present") {
      auto &block = parsed.blocks.back();
      unsigned yes, no;
      const bool sized = w[0] == "try_alloc_sized";
      const bool withAllocator = sized || w[0] == "try_alloc_with";
      const bool typedCreate = parsed.scalars && w[0] == "try_alloc_with";
      const size_t loc = typedCreate ? 5 : sized ? 4 : withAllocator ? 3 : 2;
      if (w.size() != loc + 3 || !number(w[1], block.slot) ||
          (withAllocator && !number(w[2], block.allocator)) || (sized && !number(w[3], block.extent)) || w[loc].front() != '@' ||
          !number(std::string_view(w[loc]).substr(1), block.line) ||
          !number(w[loc + 1], yes) || !number(w[loc + 2], no))
        return bad();
      if (typedCreate) {
        unsigned term;
        if (!number(w[3],term) || (w[4] != "zero_allowed" && w[4] != "positive")) return bad();
        block.byteTerm = term;
        block.positiveRequest = w[4] == "positive";
      }
      block.guard = sized ? Guard::TryAllocSized : withAllocator ? Guard::TryAllocWith :
          w[0] == "try_alloc" ? Guard::TryAlloc : Guard::Present;
      block.successors = {yes, no};
      terminated = true;
    } else if (w[0] == "return" || w[0] == "edges") {
      if ((w[0] == "return") != (w.size() == 1))
        return bad();
      for (size_t n = 1; n < w.size(); ++n) {
        if (!number(w[n], index))
          return bad();
        parsed.blocks.back().successors.push_back(index);
      }
      terminated = true;
    } else if (w[0] == "export_aggregate") {
      unsigned location;
      if (w.size() != 3 || !number(w[1], index) || w[2].front() != '@' ||
          !number(std::string_view(w[2]).substr(1), location)) return bad();
      parsed.blocks.back().instructions.push_back({Op::ExportAggregate, index, 0, location});
    } else if (w[0] == "export_null") {
      unsigned location;
      if (w.size() != 2 || w[1].front() != '@' ||
          !number(std::string_view(w[1]).substr(1), location)) return bad();
      parsed.blocks.back().instructions.push_back({Op::ExportNull, 0, 0, location});
    } else {
      static constexpr std::string_view names[]{
          "alloc", "move", "destroy", "shared",       "exclusive",
          "end",   "read", "write",   "region_alloc", "reset", "destroy_with", "export", "export_with"};
      unsigned op = 0;
      while (op < std::size(names) && names[op] != w[0])
        ++op;
      if (op == std::size(names))
        return bad();
      Instruction i{static_cast<Op>(op), 0};
      bool binary = i.op == Op::Move || i.op == Op::Shared ||
                    i.op == Op::Exclusive || i.op == Op::RegionAlloc || i.op == Op::DestroyWith || i.op == Op::ExportWith;
      if (w.size() != (binary ? 4u : 3u) || !number(w[1], i.a) ||
          (binary && !number(w[2], i.b)) || w.back().front() != '@' ||
          !number(std::string_view(w.back()).substr(1), i.line))
        return bad();
      parsed.blocks.back().instructions.push_back(i);
    }
  }
  if (stream.bad() || !terminated || parsed.blocks.empty())
    return bad();
  output = std::move(parsed);
  return {};
}
} // namespace crust
