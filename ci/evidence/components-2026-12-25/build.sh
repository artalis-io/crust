set -eu
O=/opt/homebrew/opt/llvm
cd "$(git rev-parse --show-toplevel)"
cmake -S . -B "$1" -DCMAKE_C_COMPILER=$O/bin/clang -DCMAKE_CXX_COMPILER=$O/bin/clang++ -DLLVM_DIR=$O/lib/cmake/llvm -DCRUST_FRONTEND=ON -DCRUST_SANITIZE=ON -DCRUST_PRODUCTION_QUALIFICATION=ON -DCRUST_EXTERNAL_CONTRACT_TESTS=ON
cmake --build "$1" -j4 --target crust crust-admission-audit crust-ir
