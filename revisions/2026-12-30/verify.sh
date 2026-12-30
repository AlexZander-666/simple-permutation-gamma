#!/usr/bin/env bash
# Run in a fresh checkout with Lean 4.33.1 and the pinned package binaries.
# Set PACKAGES to the absolute path of the directory containing mathlib and its dependencies.
set -euo pipefail
cd -- "$(dirname -- "$0")/lake"
: "${PACKAGES:?Set PACKAGES to the directory of pinned dependencies}"
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.33.1"
lean --version | grep -F "version 4.33.1,"
mkdir -p .lake/build/lib
mkdir .lake/build/lib/lean
export LEAN_PATH="$PWD/.lake/build/lib/lean"
while read -r name rev; do
  test "$(git -C "$PACKAGES/$name" rev-parse HEAD)" = "$rev"
  test -z "$(git -C "$PACKAGES/$name" status --porcelain -uno)"
  if test "$name" != Cli; then
    test -d "$PACKAGES/$name/.lake/build/lib/lean"
    LEAN_PATH="$LEAN_PATH:$PACKAGES/$name/.lake/build/lib/lean"
  fi
done <<< "$(python3 -IB -c 'import json; print(chr(10).join(sorted(x["name"]+" "+x["rev"] for x in json.load(open("lake-manifest.json"))["packages"])))')"
while IFS= read -r mod; do
  lean -j1 -DwarningAsError=true -o ".lake/build/lib/lean/$mod.olean" "$mod.lean"
  LEAN_SUBJECT="$mod" lean -j1 -DwarningAsError=true ../S/checks/Replay.lean
done < ../modules
