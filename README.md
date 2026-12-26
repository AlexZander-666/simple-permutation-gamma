# Two-sided gamma-positivity of the descent polynomial of simple permutations

Bowen Zuo and Xiaojuan Luo · East China University of Science and Technology<br>
Correspondence to Xiaojuan Luo (luoxj@ecust.edu.cn) · v1.0.0

[Preprint](paper.pdf) · [LaTeX source](arxiv.tar.gz) · [Lean guide](GUIDE.md) · [Reproduction record](evidence/run.json)

A permutation is simple when no consecutive string of positions of length 2 through n−1 has a consecutive set of values. For every positive integer n, the joint polynomial of descents and inverse descents on these permutations has a nonnegative integral expansion in the basis

    (st)^i (s+t)^j (1+st)^(n−1−2i−j),     i,j ≥ 0,  2i+j ≤ n−1.

This proves [Conjecture 3 of Adin, Bagno, Eisenberg, Reches and Sigron](https://doi.org/10.37236/7472). The two endpoint restrictions strengthen the support bound needed in the inverse recurrence. Expanding two mixed terms against their common denominator then removes both negative coefficients. The reversible labelling in Section 8 uses the established inequality.

## Verification

[SimpleTwoSided.simple_two_sided](https://github.com/AlexZander-666/simple-permutation-gamma/blob/8f24457bf6597119388571d3552ae8783dbb821c/formal/Theorem.lean) proves the original statement in [Claim.lean](formal/Claim.lean). The [fixed build record](https://github.com/AlexZander-666/simple-permutation-gamma/blob/23fff8dd2d0d5ab0f48fa669e6738cec3ce91c13/evidence/run.json) maps all inputs from the clean build to the source revision. See the [transcript](evidence/build.log), [declaration types and axioms](evidence/audit.log) and [per-module kernel checks](evidence/kernel.log). The proof needs no external computation certificate.

From a fresh checkout of this release, use Linux with Git, Python 3.12, GNU core utilities, GNU time and elan. The project pins Lean 4.33.1. Use the pinned external dependencies only. If the first command below fails, resolve the checksum discrepancy before continuing.

~~~bash
set -e
sha256sum --check --quiet SHA256SUMS
(cd formal && lake exe cache get)
bash reproduce.sh
~~~

With a prebuilt cache from the same nine dependency revisions, omit the cache command and set LEAN_DEPS to the absolute path of the matching packages directory. An installation outside the usual elan location also requires LEAN_ROOT to point to the Lean 4.33.1 toolchain directory. Use a directory without colons in its path. The script creates a fresh verification directory, restores and checks the flat source manifest and runs a sequential build with warnings as errors. It recompiles 49 proof modules and an additional identity check, audits 581 explicitly listed declarations, and replays all 50 compiled modules individually. A failed run leaves its log in that directory. Passing the optional --stage-only argument checks input assembly only.

The [finite calculation](checks/README.md) reproduces the numerical examples independently of the proof. To typeset the paper, run pdfLaTeX twice in the paper directory. To reproduce the PDF byte for byte, also use the same TeX installation and export SOURCE_DATE_EPOCH=1798243200 and FORCE_SOURCE_DATE=1. See [LICENSE](LICENSE) for terms.

## Contributions

Bowen Zuo coordinated the work and developed the approach through discussions with GPT. Xiaojuan Luo oversaw the research direction. The preprint describes assistance with mathematical drafting, code, verification and editing.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
