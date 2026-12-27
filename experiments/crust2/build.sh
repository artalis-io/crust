#!/bin/sh
set -eu
llvm=/opt/homebrew/Cellar/llvm/22.1.8
"$llvm/bin/clang++" -std=c++17 -arch arm64 -isysroot /Library/Developer/CommandLineTools/SDKs/MacOSX.sdk \
  -Wall -Wextra -Wpedantic -Werror -fPIC -isystem "$llvm/include" --ld-path=/opt/homebrew/bin/ld64.lld -bundle "$(dirname "$0")/extract.cpp" \
  "$llvm/lib/libclang-cpp.dylib" "$llvm/lib/libLLVM.dylib" -o "${1:?output plugin path}"
