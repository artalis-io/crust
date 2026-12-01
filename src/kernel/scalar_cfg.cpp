#include "scalar_cfg.hpp"
#include <algorithm>
#include <charconv>
#include <limits>
#include <ostream>
#include <string_view>

namespace crust {
namespace {
template <class T> bool decimal(std::string_view word, T &result) {
  if (word.empty() || (word.size() > 1 && word.front() == '0'))
    return false;
  auto parsed = std::from_chars(word.data(), word.data() + word.size(), result);
  return parsed.ec == std::errc{} && parsed.ptr == word.data() + word.size();
}
struct IntegerType {
  unsigned width, rank;
  bool sign;
};
std::optional<IntegerType> typeOf(const ScalarGraph &g, std::string_view word) {
  if (word.size() < 4 || (word.front() != 's' && word.front() != 'u'))
    return {};
  auto sep = word.find('r');
  unsigned bits, rank;
  if (sep == word.npos || !decimal(word.substr(1, sep - 1), bits) ||
      !decimal(word.substr(sep + 1), rank) || rank < 1 || rank > 5 ||
      bits != g.widths[rank - 1])
    return {};
  return IntegerType{bits, rank, word.front() == 's'};
}
bool literal(std::string_view s, IntegerType t) {
  bool negative = !s.empty() && s.front() == '-';
  if (negative)
    s.remove_prefix(1);
  std::uint64_t magnitude;
  if (!decimal(s, magnitude) || (negative && (!magnitude || !t.sign)))
    return false;
  if (t.sign) {
    auto limit = std::uint64_t{1} << (t.width - 1);
    return negative ? magnitude <= limit : magnitude < limit;
  }
  return t.width == 64 || magnitude < (std::uint64_t{1} << t.width);
}
bool term(const ScalarGraph &g, const ScalarTerm &n, std::size_t prior) {
  auto t = typeOf(g, n.type);
  if (!t || n.operands.empty())
    return false;
  const auto &op = n.operation;
  unsigned a;
  if (op == "lit")
    return n.operands.size() == 1 && literal(n.operands[0], *t);
  if (!decimal(n.operands[0], a))
    return false;
  if (op == "invariant")
    return n.operands.size() == 2 && a < 128 && literal(n.operands[1], *t);
  if (op == "param" || op == "field")
    return n.operands.size() == 1 && a < 128;
  if (a >= prior)
    return false;
  if (op == "cast")
    return n.operands.size() == 1;
  if (t->rank < 3 || g.terms[a].type != n.type)
    return false;
  if (op == "neg" || op == "inv")
    return n.operands.size() == 1 && (op != "inv" || !t->sign);
  unsigned b;
  if (n.operands.size() != 2 || !decimal(n.operands[1], b) || b >= prior)
    return false;
  if (op == "shl" || op == "shr")
    return !t->sign && typeOf(g, g.terms[b].type)->rank >= 3;
  return g.terms[b].type == n.type &&
         (op == "add" || op == "sub" || op == "mul" || op == "div" ||
          op == "rem");
}
} // namespace
bool scalarDeclaration(Program &p, const std::vector<std::string> &w) {
  if (!p.slots.empty() || !p.blocks.empty())
    return false;
  if (w[0] == "scalar_target") {
    if (p.scalars || w.size() != 10 || w[8] != "twos_complement" ||
        w[9] != "checked")
      return false;
    ScalarGraph g;
    constexpr unsigned minimum[] = {8, 16, 16, 32, 64};
    for (unsigned i = 0; i < 5; ++i)
      if (!decimal(w[i + 1], g.widths[i]) || g.widths[i] < minimum[i] ||
          g.widths[i] > 64 || (i && g.widths[i] < g.widths[i - 1]))
        return false;
    auto t = typeOf(g, w[6]);
    if (g.widths[0] != 8 || !t || t->sign ||
        (t->width != 32 && t->width != 64) || !decimal(w[7], g.pointerBytes) ||
        (g.pointerBytes != 4 && g.pointerBytes != 8))
      return false;
    g.sizeType = w[6];
    p.scalars = std::move(g);
    return true;
  }
  if (!p.scalars)
    return false;
  auto &g = *p.scalars;
  unsigned i, v;
  if (w[0] == "scalar_term") {
    if (w.size() < 5 || w.size() > 6 || !decimal(w[1], i) ||
        i != g.terms.size() || i >= 4096)
      return false;
    ScalarTerm n{w[2], w[3], {w.begin() + 4, w.end()}};
    if (!term(g, n, g.terms.size()))
      return false;
    g.terms.push_back(std::move(n));
    return true;
  }
  if (w[0] == "scalar_initialized") {
    return p.aggregate && p.aggregate->mode == PackageMode::Construct && w.size() == 3 &&
           decimal(w[1], i) && decimal(w[2], v) && v < 128 && g.resultCounts.count(i) &&
           g.resultCounts.at(i).second == 1 && g.resultInitialized.size() < 128 &&
           g.resultInitialized.emplace(i, v).second;
  }
  if (w[0] == "scalar_room" || w[0] == "scalar_result" || w[0] == "scalar_value") {
    if (!p.aggregate || p.aggregate->mode != PackageMode::Construct ||
        w.size() != 4 || !decimal(w[1], i) || i >= 128)
      return false;
    if (w[0] == "scalar_value") {
      const auto t = typeOf(g, w[2]);
      return t && literal(w[3], *t) &&
             g.resultValues.emplace(i, std::make_pair(w[2], w[3])).second;
    }
    unsigned bytes;
    const auto& children = p.aggregate->fields;
    if (std::find(children.begin(), children.end(), i) == children.end() ||
        !decimal(w[2], v) || v >= 128 || !decimal(w[3], bytes))
      return false;
    if (w[0] == "scalar_room")
      return g.resultCounts.count(i) && bytes <= (1U << 20) && g.resultRooms.size() < 128 &&
             g.resultRooms.emplace(std::make_pair(i, v), bytes).second;
    return bytes > 0 && g.resultCounts.emplace(i, std::make_pair(v, bytes)).second;
  }
  if (w.size() != 3 || !decimal(w[1], i) || !decimal(w[2], v) || i >= 128)
    return false;
  if (w[0] == "scalar_field")
    return g.fields.emplace(i, v).second;
  if (w[0] == "scalar_extent")
    return g.extentTerms.emplace(i, v).second;
  return false;
}
bool validScalarBranch(const ScalarGraph &g, const ScalarBranch &b) {
  if (b.left >= g.terms.size() || b.right >= g.terms.size() ||
      g.terms[b.left].type != g.terms[b.right].type || b.yes == b.no ||
      (b.mask != "both" && b.mask != "true" && b.mask != "false"))
    return false;
  return b.comparison == "lt" || b.comparison == "le" || b.comparison == "eq" ||
         b.comparison == "ne" || b.comparison == "gt" || b.comparison == "ge";
}
Result checkScalarBindings(const Program &p) {
  auto bad = []() { return Result{"CR900", "malformed typed scalar binding"}; };
  if (!p.scalars) {
    for (const auto &b : p.blocks)
      if (b.scalarBranch || b.byteTerm || b.positiveRequest || b.unreachable)
        return bad();
    return {};
  }
  const auto &g = *p.scalars;
  for (const auto &literalExtent : p.literals)
    if (g.extentTerms.count(literalExtent.symbol))
      return {"CR900", "extent token has both literal and typed scalar definitions"};
  const auto size = typeOf(g, g.sizeType);
  if (!size || size->sign || (size->width != 32 && size->width != 64) ||
      (p.sizeBits && p.sizeBits != size->width) || g.terms.size() > 4096 ||
      (g.pointerBytes != 4 && g.pointerBytes != 8) || g.widths[0] != 8 ||
      g.widths[1] < 16 || g.widths[3] < 32 || g.widths[4] != 64 ||
      !std::is_sorted(g.widths.begin(), g.widths.end()))
    return bad();
  for (const auto &[slot, value] : g.extentTerms)
    if (slot >= p.slots.size() || p.slots[slot].kind != Kind::Symbol ||
        value >= g.terms.size() || g.terms[value].type != g.sizeType)
      return bad();
  for (const auto &[slot, width] : g.fields)
    if (slot >= p.slots.size() || p.slots[slot].kind != Kind::Extent || !width)
      return bad();
  for (const auto& [places, bytes] : g.resultRooms) {
    const auto field = g.resultValues.find(places.second);
    if (!g.resultCounts.count(places.first) ||
        (field != g.resultValues.end() && field->second.first != g.sizeType))
      return bad();
  }
  for (const auto& claim : g.resultInitialized) {
    const auto field = g.resultValues.find(claim.second);
    if (field != g.resultValues.end() && field->second.first != g.sizeType)
      return bad();
  }
  std::map<unsigned, std::string> inputTypes, invariantValues;
  for (std::size_t id = 0; id < g.terms.size(); ++id) {
    const auto &n = g.terms[id];
    if (!term(g, n, id))
      return bad();
    unsigned i;
    if (n.operation == "field" && (!decimal(n.operands[0], i) ||
                                   !g.fields.count(i) || n.type != g.sizeType))
      return bad();
    if (n.operation == "invariant") {
      if (!decimal(n.operands[0], i))
        return bad();
      auto binding = n.type + ":" + n.operands[1];
      if (invariantValues.emplace(i, binding).first->second != binding)
        return bad();
    }
    if (n.operation == "param") {
      if (!decimal(n.operands[0], i))
        return bad();
      if (inputTypes.emplace(i, n.type).first->second != n.type)
        return bad();
    }
  }
  std::vector<bool> excluded(p.blocks.size()), retained(p.blocks.size());
  if (p.blocks.empty())
    return bad();
  retained[0] = true;
  for (const auto &b : p.blocks) {
    for (auto dest : b.successors) {
      if (dest >= retained.size())
        return bad();
      retained[dest] = true;
    }
    const bool request = b.guard == Guard::Replace || b.guard == Guard::TryAllocWith;
    if (request &&
        (!b.byteTerm || *b.byteTerm >= g.terms.size() ||
         g.terms[*b.byteTerm].type != g.sizeType ||
         (b.guard == Guard::Replace && !g.extentTerms.count(b.extent))))
      return bad();
    if ((!request && b.byteTerm) || (b.guard != Guard::TryAllocWith && b.positiveRequest))
      return bad();
    if (b.scalarBranch) {
      const auto &br = *b.scalarBranch;
      if (b.guard != Guard::None || !validScalarBranch(g, br) ||
          br.yes >= p.blocks.size() || br.no >= p.blocks.size())
        return bad();
      std::vector<unsigned> kept;
      if (br.mask != "false")
        kept.push_back(br.yes);
      else
        excluded[br.yes] = true;
      if (br.mask != "true")
        kept.push_back(br.no);
      else
        excluded[br.no] = true;
      if (b.successors != kept)
        return bad();
    } else if (b.guard == Guard::None && !b.successors.empty())
      return bad();
  }
  for (std::size_t i = 0; i < p.blocks.size(); ++i) {
    const auto &b = p.blocks[i];
    if (excluded[i] != b.unreachable ||
        (b.unreachable && (retained[i] || !b.instructions.empty() ||
                           !b.successors.empty() || b.guard != Guard::None)))
      return bad();
  }
  return {};
}
void writeScalarDeclarations(std::ostream &out, const ScalarGraph &g) {
  out << "scalar_target";
  for (auto width : g.widths)
    out << ' ' << width;
  out << ' ' << g.sizeType << ' ' << g.pointerBytes
      << " twos_complement checked\n";
  for (const auto& [child, field] : g.resultCounts)
    out << "scalar_result " << child << ' ' << field.first << ' ' << field.second << '\n';
  for (const auto& [field, value] : g.resultValues)
    out << "scalar_value " << field << ' ' << value.first << ' ' << value.second << '\n';
  for (const auto& [places, bytes] : g.resultRooms)
    out << "scalar_room " << places.first << ' ' << places.second << ' ' << bytes << '\n';
  for (const auto& [child, field] : g.resultInitialized)
    out << "scalar_initialized " << child << ' ' << field << '\n';
  for (unsigned i = 0; i < g.terms.size(); ++i) {
    const auto &t = g.terms[i];
    out << "scalar_term " << i << ' ' << t.type << ' ' << t.operation;
    for (const auto &x : t.operands)
      out << ' ' << x;
    out << '\n';
  }
  for (const auto &[i, v] : g.fields)
    out << "scalar_field " << i << ' ' << v << '\n';
  for (const auto &[i, v] : g.extentTerms)
    out << "scalar_extent " << i << ' ' << v << '\n';
}
} // namespace crust
