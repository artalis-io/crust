find_package(Python3 REQUIRED COMPONENTS Interpreter)
find_package(LLVM 22.1.8 EXACT REQUIRED CONFIG)
set(CONTRACT_DRIVER "${CMAKE_CURRENT_BINARY_DIR}/crust-contracts")
configure_file(launcher.in "${CONTRACT_DRIVER}" @ONLY)
file(CHMOD "${CONTRACT_DRIVER}" PERMISSIONS OWNER_READ OWNER_WRITE OWNER_EXECUTE
  GROUP_READ GROUP_EXECUTE WORLD_READ WORLD_EXECUTE)
if(BUILD_TESTING)
  add_test(NAME contracts-opaque-caller COMMAND "${CONTRACT_DRIVER}"
    --source ${PROJECT_SOURCE_DIR}/tests/contracts/provider.c
    --client ${PROJECT_SOURCE_DIR}/tests/contracts/client.c
    --contracts ${PROJECT_SOURCE_DIR}/tests/contracts/effects.json)
  add_test(NAME contracts-boundaries COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/check.py "${CONTRACT_DRIVER}")
  add_test(NAME contracts-private-layout-change COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/opaque.py "${CONTRACT_DRIVER}")
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-translation-faults COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/translation_faults.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --audit $<TARGET_FILE:crust-admission-audit>
    --kernel $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-scalar-obligations COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/scalars.py)
endif()
if(BUILD_TESTING)
  add_executable(initialized_constructor_native
    ../../tests/contracts/initialized/provider.c ../../tests/contracts/initialized/client.c
    ../../tests/contracts/initialized/native.c)
  target_compile_options(initialized_constructor_native PRIVATE -UNDEBUG)
  add_test(NAME initialized-constructor-native COMMAND initialized_constructor_native)
endif()
if(BUILD_TESTING)
  add_test(NAME initialized-constructor-operand-faults COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/initialized/operand_faults.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --driver ${CONTRACT_DRIVER})
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-adjusted-callee-declarations COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/adjusted_calls.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
endif()
if(BUILD_TESTING)
  add_executable(runtime_bytes_native
    ../../tests/contracts/runtime_bytes/provider.c ../../tests/contracts/runtime_bytes/client.c
    ../../tests/contracts/runtime_bytes/native.c)
  target_compile_options(runtime_bytes_native PRIVATE -UNDEBUG)
  add_test(NAME runtime-bytes-native COMMAND runtime_bytes_native)
  add_test(NAME runtime-bytes-contract-boundary COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/runtime_bytes/probe.py ${CONTRACT_DRIVER})
  add_test(NAME contracts-character-storage COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/initialized/character_types.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --audit $<TARGET_FILE:crust-admission-audit>
    --kernel $<TARGET_FILE:crust-ir>)
  add_test(NAME contracts-initialized-construction COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/initialized/source_cases.py "${CONTRACT_DRIVER}")
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-arithmetic-operands COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/arithmetic_operands.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --audit $<TARGET_FILE:crust-admission-audit>
    --kernel $<TARGET_FILE:crust-ir>)
  add_test(NAME arithmetic-native-oracle COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/adversarial/arithmetic_native.py --cc ${CMAKE_C_COMPILER})
  add_test(NAME arithmetic-source-review COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/adversarial/arithmetic_source.py --driver ${CONTRACT_DRIVER} --cc ${CMAKE_C_COMPILER})
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-conditional-byte-construction COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/conditional/source_cases.py "${CONTRACT_DRIVER}")
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-scalar-metadata COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/metadata/qualification.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --driver ${CONTRACT_DRIVER})
endif()
if(BUILD_TESTING)
  add_test(NAME symbolic-room-requires-replay COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/symbolic_room/qualification.py --driver ${CONTRACT_DRIVER})
endif()
if(BUILD_TESTING)
  add_test(NAME symbolic-bytes-require-replay COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/symbolic_bytes/qualification.py --driver ${CONTRACT_DRIVER})
endif()
if(BUILD_TESTING)
  add_test(NAME symbolic-bytes-translation-faults COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/symbolic_bytes/lowering_faults.py
    --clang ${LLVM_TOOLS_BINARY_DIR}/clang --audit $<TARGET_FILE:crust-admission-audit>
    --kernel $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-public-borrow-import COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/initialized/import_faults.py "${CONTRACT_DRIVER}")
endif()
if(BUILD_TESTING)
  add_test(NAME contracts-nullable-borrow-composition COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/initialized/nullable_composition.py "${CONTRACT_DRIVER}")
endif()

if(BUILD_TESTING AND CRUST_EXTERNAL_CONTRACT_TESTS)
  add_test(NAME configured-local-call-correspondence COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/local_calls/source_faults.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit> $<TARGET_FILE:crust-ir>)
  add_test(NAME configured-typed-memory-correspondence COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/typed_memory/source_faults.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit> $<TARGET_FILE:crust-ir>)
endif()
if(BUILD_TESTING AND CRUST_EXTERNAL_CONTRACT_TESTS)
  add_test(NAME configured-cross-unit-interface COMMAND ${Python3_EXECUTABLE}
    ${PROJECT_SOURCE_DIR}/tests/contracts/shared_field/interface_cases.py
    ${LLVM_TOOLS_BINARY_DIR}/clang $<TARGET_FILE:crust-admission-audit>)
endif()
