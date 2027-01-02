# Simple permutations and two-sided gamma coefficients

This source candidate contains the complete project sources for the combined argument.
It has no Git revision assigned. Its identity is the SHA-256 of the exact bytes of
`SHA256SUMS`. Obtain that digest independently before trusting a copy.
The 50 earlier modules match the source revision in `baseline.json`.
The next 21 and 11 supplements are separate cohorts. The final module
`G21HTriangle` is checked separately after the other 82.
The import order and hashes are in `modules.tsv`. Only `formal/` contains proof modules.
The independent variables, power-series coefficients and sixth-order example are
covered by the supplements. The main declaration `SimpleTwoSided.G21H.main`
requires a positive length and proves uniqueness only where 2i+j ≤ n−1.
The triangle formulation gives a unique function on that restricted index type.

## Checking a copy

Run the commands from the directory containing S and V. Use Python 3.11 or later
with UTF-8 support. The offline command checks both manifests, their binding,
the source graph, historical command and replay coverage, declaration locations,
types, axioms, negative controls and four dependency closures. It does not invoke Lean.

```sh
(cd S && sha256sum --quiet -c SHA256SUMS)
(cd V && sha256sum --quiet -c SHA256SUMS)
python3 -IB S/verify.py records --records V
```

## External prerequisites

Use Linux, Git, the official Lean 4.33.1 release at commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`, including LeanChecker,
and trusted dependency checkouts as specified by `lake-manifest.json`.
Supply the extracted installation root as TOOL. Its bin directory must contain lean.
Supply the package root as PACKAGES. Its immediate children must be the nine Git
checkouts named in the manifest at the specified revisions, with clean tracked files.
Eight require their prebuilt Lean libraries under `.lake/build/lib/lean`.
Cli is source only in the reference environment. For provisioning from the lock,
use copies of `lean-toolchain`, `lakefile.toml` and `lake-manifest.json` in a separate
dependency workspace. Preserve all pinned revisions and prepare the Mathlib cache
for the selected toolchain there. The Lake file describes dependencies only.
The verifier never invokes Lake, fetches data or changes package repositories.
No external libraries or project objects are bundled.

## Lean commands

Set TOOL and PACKAGES to the two roots described above. Each output directory
must be absent, outside the inputs, with an existing parent. Avoid colons in paths.
The smoke test loads the four added direct imports and compiles and replays Claim.

```sh
python3 -IB S/verify.py smoke --records V --toolchain "$TOOL" --packages "$PACKAGES" --out smoke-output
python3 -IB S/verify.py full --records V --toolchain "$TOOL" --packages "$PACKAGES" --out full-output
```

Append `--strict` to require byte identity with the recorded Linux aarch64
compiler, LeanChecker object and 12,927 external object files. The regular
mode checks the locked release and Git revisions and accepts platform-specific
binary differences. For a fresh run using S alone omit `--records V` and
`--strict`. Inspect the exit status and the new `result.json` and logs.
Use a new directory for each retry. Generated output may contain machine paths.

Each Lean invocation runs with one thread, warning errors enabled, an isolated
home and an explicit import path. The full command builds 82 modules in order,
runs LeanChecker per module, checks the audit and both type lists, then builds,
replays and checks the triangle module. The whole-function uniqueness test in
`checks/G21HNegative.lean` must fail with one specific type mismatch. The audit
enforces the allowed axioms propext, Classical.choice and Quot.sound.
The root theorem, the historical proof and the supplementary calculations have
different dependencies. See `closures.txt` for each root, required and excluded
constants, in that order. The two type lists cover 1,007 and 162 names.
The remaining inventory entry is checked by Identity.lean. The four triangle
declarations are read separately. A successful audit does not establish a
manuscript correspondence or grant publication clearance.
