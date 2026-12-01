# The upstream configuration snapshot in this fixture is for LP64.
if(APPLE AND CMAKE_SIZEOF_VOID_P EQUAL 8)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
  execute_process(COMMAND xcrun --show-sdk-path OUTPUT_VARIABLE sdk
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
  add_test(NAME contracts-source-qualification COMMAND ${Python3_EXECUTABLE} -B
    ${CMAKE_CURRENT_SOURCE_DIR}/qualification.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>
    --system ${sdk}/usr/include)
  add_library(contract_fixture_object OBJECT json-c-0.18/arraylist.c)
  target_compile_definitions(contract_fixture_object PRIVATE malloc=fixture_malloc free=fixture_free)
  target_include_directories(contract_fixture_object PRIVATE json-c-0.18)
  add_executable(contract_fixture_native native.c $<TARGET_OBJECTS:contract_fixture_object>)
  target_include_directories(contract_fixture_native PRIVATE json-c-0.18)
  target_compile_options(contract_fixture_native PRIVATE -UNDEBUG)
  add_test(NAME contracts-native-construction COMMAND contract_fixture_native)
endif()
