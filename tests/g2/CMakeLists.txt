if(APPLE AND CMAKE_SIZEOF_VOID_P EQUAL 8)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
  execute_process(COMMAND xcrun --show-sdk-path OUTPUT_VARIABLE sdk
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
  set(upstream ${CMAKE_CURRENT_SOURCE_DIR}/../g1/json-c-0.18)
  add_test(NAME contracts-source-mutation COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/qualification.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-opaque-mutation-cfg COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/opaque_cfg.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-mutation-translation-faults COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/translation_faults.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-mutation-source-continuations COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/differential/source_continuation.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-creation-operand-binding COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/creation_faults.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-target-profile-binding COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/target_faults.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_test(NAME contracts-production-scalar-graphs COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/typed_cfg.py --driver ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts
    --system ${sdk}/usr/include)
  add_library(mutation_fixture_object OBJECT ${upstream}/arraylist.c)
  target_compile_definitions(mutation_fixture_object PRIVATE
    malloc=fixture_malloc realloc=fixture_realloc free=fixture_free)
  target_include_directories(mutation_fixture_object PRIVATE ${upstream})
  add_executable(mutation_fixture_native native.c $<TARGET_OBJECTS:mutation_fixture_object>)
  target_include_directories(mutation_fixture_native PRIVATE ${upstream})
  target_compile_options(mutation_fixture_native PRIVATE -UNDEBUG)
  add_test(NAME contracts-native-mutation COMMAND mutation_fixture_native)
endif()
