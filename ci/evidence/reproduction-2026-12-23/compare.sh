#!/bin/bash
# Compare only locally compiled modules from the same trusted toolchain.
set -eu
lean=$1
base=$2
ref=$3
shift 3
dir=$(dirname "$0")
mkdir -p "$base"
"$lean" --run "$dir/Equation.lean" "$ref" >"$base/ref.txt"
for path in "$@"; do
  key=$(shasum -a256 "$path" | cut -c1-64)
  echo "$key $(stat -f %z "$path")"
  "$lean" --run "$dir/Compare.lean" "$ref" "$path"
  "$lean" --run "$dir/Equation.lean" "$path" >"$base/$key.txt"
  diff -U0 "$base/ref.txt" "$base/$key.txt" || test $? -eq 1
done
