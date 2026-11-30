"""Refresh the trusted annotation resource across timestamp-colliding builds."""
from pathlib import Path
import os
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[2]
with tempfile.TemporaryDirectory() as directory:
    tmp = Path(directory)
    (tmp / "CMakeLists.txt").write_text(f"""cmake_minimum_required(VERSION 3.20)
project(header_dependency LANGUAGES NONE)
include("{root}/cmake/StageHeader.cmake")
add_custom_target(consumer ALL)
crust_stage_header(consumer "${{CMAKE_CURRENT_SOURCE_DIR}}/crust.h" "${{CMAKE_CURRENT_BINARY_DIR}}")
""")
    header = tmp / "crust.h"
    header.write_text("#define GENERATION 1\n")
    build = tmp / "build"
    subprocess.run([sys.argv[1], "-S", tmp, "-B", build], check=True)
    original = header.stat()
    for generation in [1, 2]:
        expected = f"#define GENERATION {generation}\n"
        header.write_text(expected)
        os.utime(header,ns=(original.st_atime_ns,original.st_mtime_ns))
        subprocess.run([sys.argv[1], "--build", build], check=True)
        assert (build / "crust.h").read_text() == expected
