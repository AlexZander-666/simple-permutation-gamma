#!/usr/bin/env bash
# Run inside a local copy. No downloads, dependency rebuilds, or writes to external repositories.
set -euo pipefail
umask 077
cd "$(dirname "$0")"
base="$PWD"
sha256sum -c --quiet sources.sha256
dest=$(mktemp -d "${OUTBASE:-$base}/rebuild.XXXXXXXX")
printf 'isolated path %s\n' "$dest"
test "$(find "$dest" -mindepth 1 -maxdepth 1 |wc -l)" -eq 0
while read -r hash file; do
  [[ "$file" =~ ^[a-zA-Z0-9_.-]+$ && ! -L "$file" ]]
  cp -- "$file" "$dest/"
done < sources.sha256
cp sources.sha256 "$dest/"
cd "$dest"
sha256sum -c --quiet sources.sha256
test -z "$(find . -name '*.olean*' -print -quit)"
source ./lean-env.sh
mkdir evidence
date -u +%FT%T.%NZ |tee evidence/start
sha256sum sources.sha256 |tee evidence/source-id
printf 'cwd=%s\nLEAN_PATH=%s\nLEAN_NUM_THREADS=%s\n' "$PWD" "$LEAN_PATH" "$LEAN_NUM_THREADS" >evidence/env
uname -sm >>evidence/env
python3 --version >>evidence/env
git --version >>evidence/env
sha256sum "$toolchain/bin/lean" "$toolchain/lib/lean/LeanChecker.olean" >>evidence/env
nice -n 17 python3 -IB dependencies.py "$dep" |tee evidence/deps
mapfile -t modules < modules.txt
[[ "${modules[-1]}" == Theorem ]]
run_lean() {
  local phase="$1" name="$2" rc=0
  shift 2
  local log="evidence/$phase.$name"
  printf '%s start %s %s\n' "$(date -u +%FT%T.%NZ)" "$phase" "$name"
  /usr/bin/time -f 'exit=%x wall=%e user=%U sys=%S peak_kib=%M' -o "$log.time" \
    nice -n 17 lean -j1 -DwarningAsError=true "$@" >"$log.log" 2>&1 || rc=$?
  printf '%s\t%s\t%d\t%s\t%s\n' "$phase" "$name" "$rc" "$(date -u +%FT%T.%NZ)" "$(cat "$log.time")" >>evidence/runs.tsv
  if ((rc)) || grep -Eq '(error:|warning:|sorryAx)' "$log.log"; then
    cat "$log.log" >&2
    exit 1
  fi
}
for name in "${modules[@]}" Identity; do
  run_lean compile "$name" -o "$name.olean" "$name.lean"
  test -s "$name.olean"
done
run_lean audit Audit Audit.lean
nice -n 17 python3 -IB audit_check.py evidence/audit.Audit.log --controls |tee evidence/audit-summary
grep -Fx "SimpleTwoSided.simple_two_sided : SimpleTwoSided.Claim" evidence/compile.Identity.log
grep -Fx "'SimpleTwoSided.simple_two_sided' depends on axioms: [propext, Classical.choice, Quot.sound]" evidence/compile.Identity.log
for name in "${modules[@]}" Identity; do
  export LEAN_SUBJECT="$name"
  run_lean replay "$name" Replay.lean
  printf 'start replay %s\npassed replay %s\n' "$name" "$name" | cmp - "evidence/replay.$name.log"
done
sha256sum -c --quiet sources.sha256
cmp sources.sha256 "$base/sources.sha256"
(cd "$base"; sha256sum -c --quiet sources.sha256)
date -u +%FT%T.%NZ |tee evidence/end
echo "PASS clean compile ${#modules[@]} proof modules + Identity, axiom audit and per-module LeanChecker replay" |tee evidence/accepted
sha256sum evidence/* >verification.sha256
sha256sum -c --quiet verification.sha256
