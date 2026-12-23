#!/bin/bash
set -eu
lean=$1
root=$2
for i in 1 2 3 4 5 6 7 8; do
  dir=$root/base
  flags=()
  case $i in
    3) dir=$root/other-path ;;
    4|5) flags=(-j1) ;;
    6|7) flags=(-j1 -DElab.async=false) ;;
    8) flags=(-j4) ;;
  esac
  mkdir -p "$dir/sources" "$dir/.tmp"
  cp formal/lean/{Ownership,ResourceCFG}.lean "$dir/sources/"
  build() {
    (cd "$dir/sources" && env -i PATH=/usr/bin:/bin LC_ALL=C LEAN_PATH="$dir" TMPDIR="$dir/.tmp" "$lean" "$@" -o "$dir/$module.olean" "$module.lean")
  }
  module=Ownership
  if ! test -f "$dir/Ownership.olean"; then build; shasum -a256 "$dir/Ownership.olean"; fi
  module=ResourceCFG
  echo "$i $dir ${flags[*]}"
  build "${flags[@]}"
  mv "$dir/ResourceCFG.olean" "$root/$i.olean"
  shasum -a256 "$root/$i.olean"
done
