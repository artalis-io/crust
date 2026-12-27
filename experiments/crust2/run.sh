#!/bin/sh
set -eu
export PYTHONDONTWRITEBYTECODE=1
export PYTHONPATH=/opt/homebrew/Cellar/llvm/22.1.8/lib/python3.14/site-packages
exec /opt/homebrew/bin/python3.14 "$(dirname "$0")/inventory.py" "$@"
