find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Python3 3.9 REQUIRED COMPONENTS Interpreter)
configure_file(launcher.in crust-production @ONLY)
file(CHMOD "${CMAKE_CURRENT_BINARY_DIR}/crust-production" PERMISSIONS
 OWNER_READ OWNER_WRITE OWNER_EXECUTE GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
if(BUILD_TESTING)
  add_test(NAME abstract-client-source COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/client_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang)
endif()
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
add_library(crust-production-audit MODULE audit.cpp)
target_include_directories(crust-production-audit SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
target_link_libraries(crust-production-audit PRIVATE clang-cpp LLVM)
target_compile_options(crust-production-audit PRIVATE -Wall -Wextra -Wpedantic -Werror)
if(CRUST_SANITIZE)
  target_compile_options(crust-production-audit PRIVATE -fno-sanitize=all)
  target_link_options(crust-production-audit PRIVATE -fno-sanitize=all)
endif()
if(BUILD_TESTING)
  add_test(NAME production-frozen-namespace COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/frozen_namespace.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit>)
  add_test(NAME package-multiple-implementations COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/implementations.py
    ${CMAKE_CURRENT_BINARY_DIR}/crust-production)
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_test(NAME keel-factory-ast-mutations COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/factory.py ${LLVM_TOOLS_BINARY_DIR}/clang
    ${CRUST_KEEL_SOURCE})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  set(CRUST_NATIVE_SYSTEM_INCLUDES "" CACHE STRING "Native C system include search directories for production tests")
  set(system_includes "${CRUST_NATIVE_SYSTEM_INCLUDES}")
  if(NOT system_includes)
    if(APPLE)
      execute_process(COMMAND xcrun --show-sdk-path OUTPUT_VARIABLE sdk OUTPUT_STRIP_TRAILING_WHITESPACE
        COMMAND_ERROR_IS_FATAL ANY)
      set(system_includes "${sdk}/usr/include")
    elseif(CMAKE_LIBRARY_ARCHITECTURE)
      set(system_includes "/usr/include/${CMAKE_LIBRARY_ARCHITECTURE}" "/usr/include")
    endif()
  endif()
  set(system_args)
  foreach(dir IN LISTS system_includes)
    list(APPEND system_args --system "${dir}")
  endforeach()
  add_test(NAME keel-static-package COMMAND "${CMAKE_CURRENT_BINARY_DIR}/crust-production"
    --provider "${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c" "${CMAKE_CURRENT_SOURCE_DIR}/keel.json"
    --client "${PROJECT_SOURCE_DIR}/tests/production/reader_client.c" consume_reader
    --allocator-source "${CRUST_KEEL_SOURCE}/src/allocator.c"
    -I "${CRUST_KEEL_SOURCE}/include" --headers "${CRUST_KEEL_SOURCE}/src" ${system_args})
  add_test(NAME keel-preprocessor-parity COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/host_parity.py ${LLVM_TOOLS_BINARY_DIR}/clang
    ${CRUST_KEEL_SOURCE} ${system_includes})
  add_test(NAME production-declarator-review COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/declarator_review.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_test(NAME keel-allocator-ast-mutations COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/allocator_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang
    ${CRUST_KEEL_SOURCE})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  add_test(NAME keel-mutable-method-cases COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/method_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang ${CRUST_KEEL_SOURCE})
  add_test(NAME keel-mutating-client COMMAND "${CMAKE_CURRENT_BINARY_DIR}/crust-production"
    --provider "${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c" "${CMAKE_CURRENT_SOURCE_DIR}/keel.json"
    --client "${PROJECT_SOURCE_DIR}/tests/production/mutable_client.c" feed_reader
    --allocator-source "${CRUST_KEEL_SOURCE}/src/allocator.c"
    --method "${CMAKE_CURRENT_SOURCE_DIR}/keel-mutation.json" representable-append
    -I "${CRUST_KEEL_SOURCE}/include" --headers "${CRUST_KEEL_SOURCE}/src" ${system_args})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  add_test(NAME keel-mutation-link-boundaries COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/mutation_link.py "${CMAKE_CURRENT_BINARY_DIR}/crust-production"
    ${CRUST_KEEL_SOURCE} ${system_includes})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_test(NAME production-release-operands COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/operand_validation.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_test(NAME production-nullable-field-destruction COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/multipart_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
endif()
