#!/bin/bash
# Use only this project as a writable root. No Lake updates or installs.
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
dep="${LEAN_DEPS:-$HOME/lean-workspace/jsp-lean/.lake/packages}"
paths=("$PWD")
for d in "$dep"/*/.lake/build/lib/lean; do paths+=("$d"); done
export LEAN_PATH=$(IFS=:; printf '%s' "${paths[*]}")
export LEAN_NUM_THREADS=1
export TMPDIR="$PWD"
toolchain="${LEAN_ROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1}"
export PATH="$toolchain/bin:$PATH"
