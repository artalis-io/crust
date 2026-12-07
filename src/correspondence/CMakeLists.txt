find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
# Independent native source correspondence (N3). Its only include paths are
# LLVM's and Clang's: it cannot name the lowering, the audit consumer or the
# kernel. tests/contracts/native_correspondence/boundary.py checks the sources.
add_library(crust_correspondence STATIC correspondence.cpp)
target_compile_features(crust_correspondence PUBLIC cxx_std_17)
target_include_directories(crust_correspondence SYSTEM PUBLIC ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
include(${PROJECT_SOURCE_DIR}/cmake/LLVMRuntime.cmake)
target_compile_options(crust_correspondence PRIVATE ${crust_llvm_compile_options} -Wall -Wextra -Wpedantic -Werror)
target_link_libraries(crust_correspondence PUBLIC clang-cpp ${crust_llvm_runtime})
