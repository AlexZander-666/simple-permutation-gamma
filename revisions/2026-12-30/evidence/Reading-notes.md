# Reading the formal proof of two-sided γ-positivity

The relation column distinguishes a definition (定义), a direct proof (直证), a deduction from several results (合成), an equivalent formulation (等价), an alternative proof (替证) and external evidence (外证). The three columns `in_paper`, `in_G21H` and `in_archive` list dependencies of `SimpleTwoSided.Paper.triangle`, `SimpleTwoSided.G21H.triangle` and `SimpleTwoSided.simple_two_sided`, respectively. A separate example can be useful even when no main theorem depends on it.

The [earlier preprint](https://doi.org/10.5281/zenodo.25659480) already proves the theorem and includes both the support calculation and the induction with independent variables. This revision expands the cross-term calculation and omits the earlier labelling construction. The command on page 12 refers to the original 50-module archive. To check the current proof, follow the two full verification steps in the package README. The accompanying materials are available for scholarly inspection and verification under the terms in S/LICENSE.

In the earlier preprint, the two forms of each K on page 5 agree after evaluation at z = 1+p. The homogeneous forms are representatives used for the induction. The revised text makes the evaluation explicit.
