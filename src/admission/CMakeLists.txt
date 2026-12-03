find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
add_library(crust-admission-audit MODULE audit.cpp ../kernel/kernel.cpp ../kernel/scalar_cfg.cpp)
target_compile_definitions(crust-admission-audit PRIVATE CRUST_CONFIGURED_LOWER)
target_include_directories(crust-admission-audit SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
include(${PROJECT_SOURCE_DIR}/cmake/LLVMRuntime.cmake)
target_compile_options(crust-admission-audit PRIVATE ${crust_llvm_compile_options})
target_link_libraries(crust-admission-audit PRIVATE ${crust_clang_plugin_libraries})
target_compile_options(crust-admission-audit PRIVATE -Wall -Wextra -Wpedantic -Werror)
if(CRUST_SANITIZE)
  target_compile_options(crust-admission-audit PRIVATE -fno-sanitize=all)
  target_link_options(crust-admission-audit PRIVATE -fno-sanitize=all)
endif()
if(BUILD_TESTING)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME shared-field-operand-correspondence COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/shared_field/correspondence.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
  add_test(NAME owned-child-assignment-correspondence COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/owned_children/assignment_correspondence.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
  add_test(NAME relational-child-correspondence COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/owned_children/relational_correspondence.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit> $<TARGET_FILE:crust-ir>)
  add_test(NAME configured-scoped-declarations COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/scoped_declarations.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
  add_test(NAME configured-scoped-variadics COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/scoped_variadics.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
  add_test(NAME configured-translation-profile COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/configured_translation.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
  add_test(NAME direct-return-contract-profiles COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/direct_return_profiles.py $<TARGET_FILE:crust>
    ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts)
endif()
