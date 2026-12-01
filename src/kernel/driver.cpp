#include "reader.hpp"
#include <iostream>
#include <charconv>

int main(int argc, char** argv) {
  const bool emitWitness = argc == 2 && std::string(argv[1]) == "--witness";
  const bool ownershipOnly = argc == 2 && std::string(argv[1]) == "--ownership";
  const bool roundTrip = argc == 2 && std::string(argv[1]) == "--dump";
  std::optional<std::int64_t> expected;
  if (argc == 3 && std::string_view(argv[1]) == "--expect-return") {
    std::string_view digits(argv[2]);
    std::int64_t value;
    auto parsed = std::from_chars(digits.begin(),digits.end(),value);
    if (parsed.ec != std::errc{} || parsed.ptr != digits.end()) return 2;
    expected = value;
  }
  if (!expected && argc != 1 && !emitWitness && !ownershipOnly && !roundTrip) {
    std::cerr << "usage: crust-ir [--ownership|--witness|--dump|--expect-return INTEGER]\n";
    return 2;
  }
  std::string witness;
  crust::Program program;
  auto result = crust::parse(std::cin, program);
  if (result.code.empty() && roundTrip) {
    std::cout << crust::dump(program);
    return 0;
  }
  if (result.code.empty())
    result = emitWitness ? crust::verifyWithWitness(program, witness) :
        ownershipOnly ? crust::verifyOwnership(program) : crust::verify(program,expected);
  if (result.code.empty()) {
    if (emitWitness) std::cout << witness;
    else if (program.scalarSignatureBits) std::cout << "native-invocation-checked\n";
    else if (program.scalars) std::cout << "ownership-conditional-on-arithmetic\n";
    else std::cout << "verified\n";
    return 0;
  }
  std::cerr << result.code << ' ' << result.line << ' ' << result.message
            << '\n';
  return result.code.substr(0, 3) == "CR9" ? 2 : 1;
}
