cmake_minimum_required(VERSION 3.20)
project(CRust LANGUAGES C CXX)
set(CMAKE_CXX_STANDARD 17)
set(CMAKE_CXX_STANDARD_REQUIRED ON)
set(CMAKE_CXX_EXTENSIONS OFF)
include(CTest)
option(CRUST_FRONTEND "Build Clang C frontend" ON)
option(CRUST_SANITIZE "Instrument project targets with ASan and UBSan" OFF)
if(CRUST_SANITIZE)
  add_compile_options(-fsanitize=address,undefined -fno-omit-frame-pointer)
  add_link_options(-fsanitize=address,undefined)
endif()
add_subdirectory(src/kernel)
add_subdirectory(src/package)
if(CRUST_FRONTEND)
  add_subdirectory(src/frontend)
  add_subdirectory(src/production)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  find_package(Python3 REQUIRED COMPONENTS Interpreter)
  add_test(NAME coverage COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/ci/coverage.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME adversarial COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/review/review.py $<TARGET_FILE:crust>)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME construction-paths COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/construction_paths.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/examples/partial_cleanup.c)
endif()
set(CRUST_KEEL_SOURCE "" CACHE PATH "Optional Keel checkout for the native lifecycle test")
if(BUILD_TESTING AND CRUST_KEEL_SOURCE)
  add_executable(keel_reader_lifecycle tests/keel/reader_lifecycle.c
    tests/production/mutable_client.c
    ${CRUST_KEEL_SOURCE}/src/allocator.c
    ${CRUST_KEEL_SOURCE}/src/protocols/http/http_body_reader_buffer.c)
  target_compile_features(keel_reader_lifecycle PRIVATE c_std_11)
  target_compile_options(keel_reader_lifecycle PRIVATE -UNDEBUG)
  target_include_directories(keel_reader_lifecycle PRIVATE ${CRUST_KEEL_SOURCE}/include)
  add_test(NAME keel-native-lifecycle COMMAND keel_reader_lifecycle)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME immutable-dispatch COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/dispatch.py $<TARGET_FILE:crust>
    ${PROJECT_SOURCE_DIR}/tests/frontend/deep.c)
endif()
if(BUILD_TESTING AND CRUST_FRONTEND)
  add_test(NAME embedded-header-rebuild COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/frontend/embed_dependency.py ${CMAKE_COMMAND})
endif()
