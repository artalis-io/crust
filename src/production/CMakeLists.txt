set(CRUST_KEEL_SOURCE "" CACHE PATH "Optional Keel checkout for the native lifecycle test")
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_executable(keel_reader_lifecycle ${PROJECT_SOURCE_DIR}/tests/keel/reader_lifecycle.c
    ${PROJECT_SOURCE_DIR}/tests/production/mutable_client.c
    ${CRUST_KEEL_SOURCE}/src/allocator.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c)
  target_compile_features(keel_reader_lifecycle PRIVATE c_std_11)
  target_compile_options(keel_reader_lifecycle PRIVATE -UNDEBUG)
  target_include_directories(keel_reader_lifecycle PRIVATE ${CRUST_KEEL_SOURCE}/include)
  add_test(NAME keel-native-lifecycle COMMAND keel_reader_lifecycle)
endif()
find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Python3 3.9 REQUIRED COMPONENTS Interpreter)
configure_file(launcher.in crust-production @ONLY)
file(CHMOD "${CMAKE_CURRENT_BINARY_DIR}/crust-production" PERMISSIONS
 OWNER_READ OWNER_WRITE OWNER_EXECUTE GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
if(BUILD_TESTING)
  add_test(NAME abstract-client-source COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/client_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang)
endif()
find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
find_package(Clang REQUIRED CONFIG HINTS "${LLVM_DIR}/../clang")
add_library(crust-production-audit MODULE audit.cpp)
target_include_directories(crust-production-audit PRIVATE ${CMAKE_CURRENT_SOURCE_DIR})
target_include_directories(crust-production-audit SYSTEM PRIVATE ${LLVM_INCLUDE_DIRS} ${CLANG_INCLUDE_DIRS})
include(${PROJECT_SOURCE_DIR}/cmake/LLVMRuntime.cmake)
target_compile_options(crust-production-audit PRIVATE ${crust_llvm_compile_options})
target_link_libraries(crust-production-audit PRIVATE ${crust_clang_plugin_libraries})
target_compile_options(crust-production-audit PRIVATE -Wall -Wextra -Wpedantic -Werror)
if(CRUST_SANITIZE)
  target_compile_options(crust-production-audit PRIVATE -fno-sanitize=all)
  target_link_options(crust-production-audit PRIVATE -fno-sanitize=all)
endif()
add_library(crust_qualification_link package/link.cpp)
target_include_directories(crust_qualification_link PUBLIC ${CMAKE_CURRENT_SOURCE_DIR}/package)
target_link_libraries(crust_qualification_link PUBLIC crust_package)
add_executable(crust-package-check package/check.cpp)
target_link_libraries(crust-package-check PRIVATE crust_qualification_link)
set_target_properties(crust-package-check PROPERTIES RUNTIME_OUTPUT_DIRECTORY "${CMAKE_BINARY_DIR}/src/package")
if(BUILD_TESTING)
  add_executable(legacy_package_tests ${PROJECT_SOURCE_DIR}/tests/production/package_link.cpp)
  target_link_libraries(legacy_package_tests PRIVATE crust_qualification_link)
  add_test(NAME qualification-linked-packages COMMAND legacy_package_tests)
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
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_test(NAME production-window-advance COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/window_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
endif()
if(BUILD_TESTING)
  add_test(NAME callback-scoped-span COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/borrow_callbacks.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit>)
endif()
include(${PROJECT_SOURCE_DIR}/tests/production/caller.cmake)
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  foreach(suite IN ITEMS construction10_cases m10_operands compact_cases growth_cases error_frame_cases)
    add_test(NAME production-${suite} COMMAND ${Python3_EXECUTABLE} -B
      ${PROJECT_SOURCE_DIR}/tests/production/${suite}.py ${LLVM_TOOLS_BINARY_DIR}/clang
      $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
  endforeach()
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  add_test(NAME production-slice-exports COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/slice_export_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_executable(keel_multipart_native
    ${CRUST_KEEL_SOURCE}/tests/protocols/http/test_http_multipart_stream.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_multipart.c
    ${CRUST_KEEL_SOURCE}/src/allocator.c ${CRUST_KEEL_SOURCE}/src/allocator_default_stdlib.c)
  target_compile_features(keel_multipart_native PRIVATE c_std_11)
  target_compile_options(keel_multipart_native PRIVATE -UNDEBUG)
  target_include_directories(keel_multipart_native PRIVATE ${CRUST_KEEL_SOURCE}/include
    ${CRUST_KEEL_SOURCE}/vendor ${CRUST_KEEL_SOURCE}/src
    ${CRUST_KEEL_SOURCE}/src/protocols/http)
  add_test(NAME keel-native-multipart-stream COMMAND keel_multipart_native)
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  foreach(suite IN ITEMS parser_entry_cases composition_cases counter_guard_cases search_prefix_cases)
    add_test(NAME production-${suite} COMMAND ${Python3_EXECUTABLE} -B
      ${PROJECT_SOURCE_DIR}/tests/production/${suite}.py ${LLVM_TOOLS_BINARY_DIR}/clang
      $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
  endforeach()
endif()
set(CRUST_HULL_SOURCE "" CACHE PATH "Optional Hull source for the Lua multipart consumer check")
if(BUILD_TESTING AND CRUST_HULL_SOURCE AND CRUST_KEEL_SOURCE AND APPLE)
  add_test(NAME production-pull-consumer COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/consumer11_cases.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
    --audit $<TARGET_FILE:crust-production-audit> --hull ${CRUST_HULL_SOURCE} ${system_args})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE AND APPLE)
  foreach(suite IN ITEMS metadata12_cases loop12_cases factory12_cases)
    add_test(NAME production-${suite} COMMAND ${Python3_EXECUTABLE} -B
      ${PROJECT_SOURCE_DIR}/tests/production/${suite}.py ${LLVM_TOOLS_BINARY_DIR}/clang
      $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
  endforeach()
endif()
if(BUILD_TESTING AND CRUST_HULL_SOURCE AND CRUST_KEEL_SOURCE AND APPLE)
  set(lua_dir ${CRUST_HULL_SOURCE}/vendor/lua)
  set(hull_keel ${CRUST_HULL_SOURCE}/vendor/keel)
  set(lua_core lapi lauxlib lcode lctype ldebug ldo ldump lfunc lgc llex lmem lobject
               lopcodes lparser lstate lstring ltable ltm lundump lvm lzio)
  list(TRANSFORM lua_core PREPEND "${lua_dir}/")
  list(TRANSFORM lua_core APPEND ".c")
  add_executable(hull_copy12_native ${PROJECT_SOURCE_DIR}/tests/production/lua_copy12_native.c
    ${lua_core} ${hull_keel}/src/protocols/http/http_body_reader_multipart.c
    ${hull_keel}/src/allocator.c ${hull_keel}/src/allocator_default_stdlib.c)
  target_compile_features(hull_copy12_native PRIVATE c_std_11)
  target_compile_options(hull_copy12_native PRIVATE -UNDEBUG)
  target_include_directories(hull_copy12_native PRIVATE ${lua_dir} ${hull_keel}/include ${hull_keel}/src)
  add_test(NAME hull-native-copy-after-parser-destruction COMMAND hull_copy12_native)
endif()
if(BUILD_TESTING AND CRUST_HULL_SOURCE AND CRUST_KEEL_SOURCE AND APPLE)
  add_test(NAME production-retirement12 COMMAND ${Python3_EXECUTABLE} -B
    ${PROJECT_SOURCE_DIR}/tests/production/retirement12_cases.py ${LLVM_TOOLS_BINARY_DIR}/clang
    $<TARGET_FILE:crust-production-audit> ${CRUST_HULL_SOURCE} ${system_includes})
endif()
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_executable(metadata12_native ${PROJECT_SOURCE_DIR}/tests/production/metadata12_native.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_multipart.c ${CRUST_KEEL_SOURCE}/src/allocator.c)
  target_include_directories(metadata12_native PRIVATE ${CRUST_KEEL_SOURCE}/include ${CRUST_KEEL_SOURCE}/src)
  target_compile_options(metadata12_native PRIVATE -UNDEBUG)
  add_test(NAME keel-native-metadata-faults COMMAND metadata12_native)
endif()
if(BUILD_TESTING AND CRUST_HULL_SOURCE AND CRUST_KEEL_SOURCE AND APPLE)
  foreach(suite IN ITEMS hull_limits12_cases lua_copy12_cases)
    add_test(NAME production-${suite} COMMAND ${Python3_EXECUTABLE} -B
      ${PROJECT_SOURCE_DIR}/tests/production/${suite}.py --clang ${LLVM_TOOLS_BINARY_DIR}/clang
      --audit $<TARGET_FILE:crust-production-audit> --hull ${CRUST_HULL_SOURCE} ${system_args})
  endforeach()
endif()
