#include "reader.hpp"
#include <charconv>
#include <istream>
#include <iterator>
#include <sstream>
#include <string_view>

namespace crust {
namespace {
bool number(std::string_view word, unsigned &value) {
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
    if (w[0] == "interface_result") {
      if (w.size() != 4 || !parsed.blocks.empty() || !parsed.slots.empty() ||
          !parsed.interfaceLayout.empty()) return bad();
      parsed.interfaceLayout = w[1];
      parsed.interfaceMember = w[2];
      parsed.interfaceType = w[3];
    } else if (w[0] == "slot") {
      if (!parsed.blocks.empty() || w.size() != 3 || !number(w[1], index) ||
          index != parsed.slots.size() || index >= 128 ||
          (w[2] != "owner" && w[2] != "loan" && w[2] != "region" &&
           w[2] != "child" && w[2] != "allocator"))
        return bad();
      parsed.slots.push_back({w[1], w[2] == "owner"    ? Kind::Owner
                                    : w[2] == "loan"   ? Kind::Loan
                                    : w[2] == "region" ? Kind::Region
                                                       : w[2] == "child" ? Kind::Child : Kind::Allocator});
    } else if (w[0] == "block") {
      if (!terminated || w.size() != 2 || !number(w[1], index) ||
          index != parsed.blocks.size() || index >= 8192)
        return bad();
      parsed.blocks.emplace_back();
      terminated = false;
    } else if (terminated) {
      return bad();
    } else if (w[0] == "try_alloc" || w[0] == "try_alloc_with" || w[0] == "present") {
      auto &block = parsed.blocks.back();
      unsigned yes, no;
      const bool withAllocator = w[0] == "try_alloc_with";
      const size_t loc = withAllocator ? 3 : 2;
      if (w.size() != loc + 3 || !number(w[1], block.slot) ||
          (withAllocator && !number(w[2], block.allocator)) || w[loc].front() != '@' ||
          !number(std::string_view(w[loc]).substr(1), block.line) ||
          !number(w[loc + 1], yes) || !number(w[loc + 2], no))
        return bad();
      block.guard = withAllocator ? Guard::TryAllocWith :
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
