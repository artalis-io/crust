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
