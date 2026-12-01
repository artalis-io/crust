find_package(Python3 REQUIRED COMPONENTS Interpreter)
add_test(NAME contracts-first-member-lifecycle COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/projected_cases.py ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts)
add_test(NAME projection-independent-review COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/review_projection.py $<TARGET_FILE:crust>)
add_test(NAME views-independent-review COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/review_lifetimes.py $<TARGET_FILE:crust-ir>)
add_test(NAME projected-package-independent-review COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/review_link.py ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts)
find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
add_test(NAME contracts-first-member-binding-fault COMMAND ${Python3_EXECUTABLE}
  ${CMAKE_CURRENT_SOURCE_DIR}/projection_fault.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
  --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir>)
if(CRUST_EXTERNAL_CONTRACT_TESTS AND APPLE AND CMAKE_SIZEOF_VOID_P EQUAL 8)
  execute_process(COMMAND xcrun --show-sdk-path OUTPUT_VARIABLE sdk
    OUTPUT_STRIP_TRAILING_WHITESPACE COMMAND_ERROR_IS_FATAL ANY)
  add_test(NAME contracts-acquired-byte-views COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/hts_cases.py --driver ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts
    --system ${sdk}/usr/include)
  add_test(NAME contracts-view-operand-faults COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/hts_operand_faults.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-admission-audit> --kernel $<TARGET_FILE:crust-ir> --system ${sdk}/usr/include)
  add_test(NAME byte-view-closed-production-boundary COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/hts/construction/probe_closed.py --driver ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts
    --system ${sdk}/usr/include)
  add_test(NAME byte-view-construction-boundary COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/hts/construction/check.py --driver ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts
    --system ${sdk}/usr/include)
  add_executable(byte_view_lifecycle_native hts/native.c)
  target_include_directories(byte_view_lifecycle_native PRIVATE hts/upstream)
  target_compile_options(byte_view_lifecycle_native PRIVATE -UNDEBUG)
  add_test(NAME byte-view-native-replacement COMMAND byte_view_lifecycle_native)
  add_test(NAME contracts-public-view-review COMMAND ${Python3_EXECUTABLE}
    ${CMAKE_CURRENT_SOURCE_DIR}/review_public_views.py --driver ${PROJECT_BINARY_DIR}/src/contracts/crust-contracts
    --system ${sdk}/usr/include)
endif()
