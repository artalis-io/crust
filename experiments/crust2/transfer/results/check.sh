#!/bin/sh
set -eu
cd "$(dirname "$0")"
python=/opt/homebrew/bin/python3.14
"$python" -B validate.py
cd ../../../..
git verify-commit 79e1918
git verify-commit 9b559e1
git diff --exit-code 79e1918 -- experiments/crust2 ':!experiments/crust2/r4/results' ':!experiments/crust2/transfer'
shasum -c experiments/crust2/r4/freeze/*.sha256
"$python" -B experiments/crust2/transfer/registration/preserve.py verify
shasum -c experiments/crust2/transfer/registration/keel.sha256
