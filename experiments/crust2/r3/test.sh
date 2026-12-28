#!/bin/sh
set -eu
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=/opt/homebrew/Cellar/llvm/22.1.8/lib/python3.14/site-packages
export PATH="$HOME/.local/share/crust/toolchains/lean-4.19.0-darwin_aarch64/bin:$PATH"
exec /opt/homebrew/bin/python3.14 audit.py "${1:?new result directory}"
