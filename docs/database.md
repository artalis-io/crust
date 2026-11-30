# Compilation database profile

The database adapter supports `crust check -p DIR SOURCE` and `crust dump-ir -p DIR SOURCE` for a single reviewed translation unit. It reads DIR/compile_commands.json, checks its declarative profile, then uses the fixed in-memory frontend. It never invokes a recorded command or opens its output file.

Use a JSON array containing one object with exactly three keys. The directory must be absolute. The file must resolve to SOURCE relative to that directory and share its containing directory. A hard link to the same bytes in a different directory could select different sibling headers. The arguments array must have this order, where CLANG is the configured LLVM tools directory followed by /clang:

```json
[{
  "directory": "/absolute/project",
  "file": "example.c",
  "arguments": [
    "CLANG", "--no-default-config", "-xc", "-std=c11", "-pedantic-errors",
    "-Werror", "-nostdinc", "-I", "include", "-c", "example.c", "-o", "example.o"
  ]
}]
```

The final -o pair is optional. The adapter checks the production header chosen by quoted-include lookup against the bundled header byte for byte, including shadowing by the source directory. Inputs with duplicate fields, escaped field names, additional flags, a shell command, an alternative compiler, or multiple entries fail closed. The database size limit is 64 KiB. Generating a profile for this checker does not verify another build. Pin source and header snapshots, the actual compiler and its default target, the production environment including compiler-related environment variables, and linker-selected contract implementations independently. This adapter checks a configuration declaration. Attestation of the actual build is an open obligation.
