#!/usr/bin/env bash
# From a fresh checkout, with the locked packages available under formal/.lake/packages.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_DEPS="${LEAN_DEPS:-$PWD/formal/.lake/packages}"
export LEAN_ROOT="${LEAN_ROOT:-$HOME/.elan/toolchains/leanprover--lean4---v4.33.1}"
test -d "$LEAN_DEPS/mathlib" && test -x "$LEAN_ROOT/bin/lean" || { echo 'Check the dependency cache and Lean installation.' >&2; exit 1; }
work=$(mktemp -d "$PWD/verify.XXXXXXXX")
while read -r hash file; do
  [[ "$file" =~ ^[a-zA-Z0-9_.-]+$ ]]
  src=formal/$file
  if [[ ! -f "$src" ]]; then src=verification/$file; fi
  cp -- "$src" "$work/$file"
done < verification/sources.sha256
cp verification/sources.sha256 "$work/"
(cd "$work"; sha256sum --check --quiet sources.sha256)
if [[ "${1:-}" == '--stage-only' ]]; then echo "Staged $work"; exit 0; fi
bash "$work/check.sh"
