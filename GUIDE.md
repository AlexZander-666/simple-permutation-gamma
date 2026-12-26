# From the conjecture to the Lean theorem

The namespace in this table is SimpleTwoSided. The [declaration inventory](formal/declarations.tsv) gives module, source line, declaration kind and full name. [Identity.lean](formal/Identity.lean) checks the result both as Claim and as the explicit quantified equality. It also derives the negation of Counterexample. The auxiliary programs in verification are run as scripts and are outside the proof import graph.

| Paper | Formal statement and role |
|---|---|
| §1 | [Claim](formal/Claim.lean) sums over all equivalences of Fin n with itself. Adding one to both positions and values preserves order and adjacency. The membership equivalence between half-open position and value intervals of the same length is exactly the block condition for a bijection. The guard 2i+j ≤ n−1 ensures that natural subtraction in the exponent is exact. |
| §2 | [RunWord.inverse_stat, support and legal_exists_unique](formal/RunWord.lean) relate the run encoding to inverse descents, both endpoint inequalities and the inverse map. [Basis.unique](formal/Basis.lean) concerns only the admissible pairs. Values of a witness g outside the summation triangle are irrelevant. |
| §3 | [Blocks.main](formal/BlockFinal.lean) obtains the cleared substitution equation from the actual finite permutation sums. |
| §4 | [Grid.main](formal/GridFinal.lean) gives the recurrence for the full enumerator. [Formal.inverse_equation](formal/InverseSeries.lean) and [Formal.reduced](formal/Eliminate.lean) use the corresponding power series identities with denominators cleared. |
| §5 | [Bridge.linear_small](formal/BridgeAll.lean) applies the linear operator only after recovering integral coefficients and bounding their support. |
| §6 | [Formal.mix_pay and rhs_cut](formal/Absorption.lean) subtract the constant mixed contribution and establish dependence on lower degrees. [Formal.gp_rhs](formal/PositiveRhs.lean) certifies the nonnegative part of the recurrence. |
| §7 | [Formal.all_coeff, Formal.positive and simple_two_sided](formal/Theorem.lean) use strong induction, [Bridge.integral](formal/BridgeFinal.lean) and [Bridge.small_cases](formal/BridgeLow.lean). The last covers lengths one through three. |
| §8 | The paper gives a consequence of the nonnegative expansion. The executable labelling examples are separate finite checks. The final Lean theorem makes no claim about execution traces or priority. |

## Two equivalent routes through the recurrence

The paper starts with an integral expansion that may have negative coefficients. It then proves nonnegativity. The formal proof establishes membership in a cone of nonnegative rational combinations, converts membership to a natural expansion by triangular elimination, and uses support for the resulting natural expansion at the next induction step. The induction does not assume positivity of the current row.

With B the linear part, write Z = S − B(S) and let Y denote the constant mixed contribution in the paper's equation (16). Lean works with U = Z − Y. The cleared equation for U has a term (1 − C)U and a term involving the derivative of S times Z. The factors of positive order explain why the induction can use only lower coefficients. The proof uses identities of formal power series, without analytic convergence assumptions.

The theorem is unconditional. Its axiom closure is propext, Classical.choice and Quot.sound. The [kernel transcript](evidence/kernel.log) is distinct from the [audit of printed declarations](evidence/audit.log). The [run table](evidence/runs.tsv) records phase, module, exit code, UTC time and resource data. Timings vary by machine.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
