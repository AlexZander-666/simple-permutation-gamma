# Two-sided γ-positivity of the descent polynomial of simple permutations

Bowen Zuo and Xiaojuan Luo, East China University of Science and Technology.

[Read the manuscript](main.pdf). The theorem proves the Adin–Bagno–Eisenberg–Reches–Sigron conjecture for all positive lengths. Uniqueness concerns coefficients indexed by nonnegative pairs with 2i+j ≤ n−1. The [earlier preprint](https://doi.org/10.5281/zenodo.25659480) already contains the main theorem. The earlier manuscript already contains the signed support calculation and the induction in independent variables. This revision reorganises these arguments, gives more detail on the cross terms and omits the separate labelling construction. See the final page of the paper for the authors’ roles and the use of AI.

## Which version to use

| Version | Modules | Entry point |
|---|---:|---|
| [Original repository](https://github.com/AlexZander-666/simple-permutation-gamma/tree/23fff8dd2d0d5ab0f48fa669e6738cec3ce91c13) | 50 | The command `bash reproduce.sh` on page 12 refers to the original repository. |
| Reference sources in S | 83 | S/verify.py with the reference records in V |
| This package | 85 | Both verification programs below, in order |

The full 85-module check requires Linux aarch64 and byte-identical tools and imported dependencies. The installed packages must match the recorded commits and the strict check compares the contents of 12,927 external files. On other platforms the non-strict check described in S/README.md only covers the first 83 modules. No cross-platform claim is made for the full check.

## Proof

The project has 85 modules. The [source inventory](S/modules.tsv) gives the first 83. The two additional files are Seat.lean and Paper.lean. The theorem SimpleTwoSided.Paper.triangle implements the triangular index set. The correspondence in formal-map.tsv uses manuscript line numbers and the declaration tables. The files under V are reference inputs from the earlier 83-module check. Their timestamps and description apply to that check only.

Follow [the installation notes](S/README.md) for Lean 4.33.1, Git and the pinned dependencies. TOOL points to the toolchain root and PACKAGES to the common parent of the package checkouts. Choose fresh output directories. From the directory containing INPUTS run

```sh
sha256sum --check --quiet INPUTS
python3 -IB S/verify.py records --records V
python3 -IB S/verify.py full --strict --records V --toolchain "$TOOL" --packages "$PACKAGES" --out cold
python3 -IB verify85.py . cold full "$PACKAGES" "$TOOL"
```

The final command checks the complete cold report, compiles and replays the last two modules, runs Types.lean and compares its output byte for byte with types.log. It checks all 1,233 transcript entries and 596 references to them, matches the 2,171 constants and 12,155 distinct project dependency edges, and checks the exact membership of all 11 listed closures. The claim table contains 95 rows. Its line references and excerpt hashes are checked mechanically. Assessing whether each passage follows mathematically still requires reading the text and the declarations. Compare full/result.json with the digest of INPUTS and cold/result.json. Installation paths can affect local logs. External dependency binaries are not included.

## Exact target and version

The 85-module check above is sufficient for the proof source package. The repository also includes a flat copy of these modules and one extra module, ManuscriptContract, which checks both triangle proofs and the earlier existence theorem. For this separate 86-module check, use a fresh checkout, Lean 4.33.1 on PATH and the same pinned packages. From this directory run

```sh
PACKAGES="$PACKAGES" bash verify.sh
```

The 86-module build has its own [record](evidence/run.json). The [index notes](evidence/Reading-notes.md) explain the relation and dependency columns. INPUTS is the file list for the article and the 85-module check. The root SHA256SUMS covers the repository including the additional target. Cite this manuscript as the 30 December 2026 revision. The root CITATION.cff describes the earlier software release.

## Article

The compiled article is supplied unchanged. To preserve INPUTS, work in a separate copy when typesetting. Obtain dmtcs-episciences.cls separately from the [journal](https://dmtcs.episciences.org/en/for-authors) and run pdfLaTeX three times on main.tex. The class is owned by its respective authors. See [the licence](S/LICENSE) for the authors’ material.
