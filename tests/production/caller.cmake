if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_executable(keel_llhttp_forward_native
    ${PROJECT_SOURCE_DIR}/tests/production/caller_native.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http1_parser_llhttp.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c
    ${CRUST_KEEL_SOURCE}/src/allocator.c
    ${CRUST_KEEL_SOURCE}/src/allocator_default_stdlib.c
    ${CRUST_KEEL_SOURCE}/vendor/llhttp/api.c
    ${CRUST_KEEL_SOURCE}/vendor/llhttp/http.c
    ${CRUST_KEEL_SOURCE}/vendor/llhttp/llhttp.c)
  target_compile_features(keel_llhttp_forward_native PRIVATE c_std_11)
  target_compile_options(keel_llhttp_forward_native PRIVATE -UNDEBUG)
  target_include_directories(keel_llhttp_forward_native PRIVATE ${CRUST_KEEL_SOURCE}/include
    ${CRUST_KEEL_SOURCE}/vendor/llhttp)
  add_test(NAME keel-llhttp-native-forwarding COMMAND keel_llhttp_forward_native)
  if(APPLE)
    add_test(NAME keel-llhttp-scoped-forwarding COMMAND ${Python3_EXECUTABLE} -B
      ${PROJECT_SOURCE_DIR}/tests/production/caller_cases.py "${CMAKE_CURRENT_BINARY_DIR}/crust-production"
      ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-production-audit> ${CRUST_KEEL_SOURCE} ${system_includes})
  endif()
endif()
