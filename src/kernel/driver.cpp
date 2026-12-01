#include "reader.hpp"
#include <iostream>

int main(int argc, char** argv) {
  const bool emitWitness = argc == 2 && std::string(argv[1]) == "--witness";
  const bool ownershipOnly = argc == 2 && std::string(argv[1]) == "--ownership";
  if (argc != 1 && !emitWitness && !ownershipOnly) {
    std::cerr << "usage: crust-ir [--ownership|--witness]\n";
    return 2;
  }
  std::string witness;
  crust::Program program;
  auto result = crust::parse(std::cin, program);
  if (result.code.empty())
    result = emitWitness ? crust::verifyWithWitness(program, witness) :
        ownershipOnly ? crust::verifyOwnership(program) : crust::verify(program);
  if (result.code.empty()) {
    if (emitWitness) std::cout << witness;
    else if (program.scalars) std::cout << "ownership-conditional-on-arithmetic\n";
    else std::cout << "verified\n";
    return 0;
  }
  std::cerr << result.code << ' ' << result.line << ' ' << result.message
            << '\n';
  return result.code.substr(0, 3) == "CR9" ? 2 : 1;
}
