import Claim
import Kernel
import BridgeAlgebra
import Common
import GridSort
import BlockProj
import Basis
import RunWord
import PosOps
import SeriesBase
import LinearDef
import BridgeMap
import GridLabels
import BlockTouch
import BridgeNat
import BridgeLow
import BridgeLower
import Weights
import Euler
import BridgeJet
import BridgeCone
import BridgeProbe
import GridWeight
import BlockLayout
import Agreement
import InverseJet
import BridgeOperator
import BridgeTriangular
import GridTransform
import BlockDescent
import BlockCut
import GridJet
import BridgeLinear
import BridgeFinal
import Signed
import GridOp
import BlockCount
import BridgeAll
import Weighted
import Cells
import GridFinal
import BlockBinary
import BlockSub
import Orbit
import Representative
import InverseSeries
import BlockFinal
import Support
import RationalPart
import Link
import RegularCorrection
import Recovery
import Eliminate
import Components
import Absorption
import PositiveRhs
import Examples
import Theorem
import G21Geom
import Coordinates
import Four
import Identity
import G21Deriv
import Rows
import G21Match
import G21Weight
import G21Table
import G21Eval
import G21Lift
import G21Return
import G21KLead
import G21KRem
import G21HMain
import G21NBase
import G21TColumns
import G21KCoeff
import G21N
import G21TParts
import G21KEight
import G21TFactors
import G21KDelta
import G21T
set_option pp.fullNames true
set_option pp.universes true
set_option pp.proofs false
set_option pp.maxSteps 5000000
set_option pp.deepTerms true
#check @SimpleTwoSided.G21K.c₁
#print axioms SimpleTwoSided.G21K.c₁
#check @SimpleTwoSided.G21K.c₂
#print axioms SimpleTwoSided.G21K.c₂
#check @SimpleTwoSided.G21K.b₁
#print axioms SimpleTwoSided.G21K.b₁
#check @SimpleTwoSided.G21K.b₂
#print axioms SimpleTwoSided.G21K.b₂
#check @SimpleTwoSided.G21K.d₁
#print axioms SimpleTwoSided.G21K.d₁
#check @SimpleTwoSided.G21K.d₂
#print axioms SimpleTwoSided.G21K.d₂
#check @SimpleTwoSided.G21K.r₁
#print axioms SimpleTwoSided.G21K.r₁
#check @SimpleTwoSided.G21K.r₂
#print axioms SimpleTwoSided.G21K.r₂
#check @SimpleTwoSided.G21K.shape₁
#print axioms SimpleTwoSided.G21K.shape₁
#check @SimpleTwoSided.G21K.shape₂
#print axioms SimpleTwoSided.G21K.shape₂
#check @SimpleTwoSided.G21K.remainder₁
#print axioms SimpleTwoSided.G21K.remainder₁
#check @SimpleTwoSided.G21K.remainder₂
#print axioms SimpleTwoSided.G21K.remainder₂
#check @SimpleTwoSided.G21K.grade_c₁
#print axioms SimpleTwoSided.G21K.grade_c₁
#check @SimpleTwoSided.G21K.grade_c₂
#print axioms SimpleTwoSided.G21K.grade_c₂
#check @SimpleTwoSided.G21K.ev_c₁
#print axioms SimpleTwoSided.G21K.ev_c₁
#check @SimpleTwoSided.G21K.ev_c₂
#print axioms SimpleTwoSided.G21K.ev_c₂
#check @SimpleTwoSided.G21K.ev_r₁
#print axioms SimpleTwoSided.G21K.ev_r₁
#check @SimpleTwoSided.G21K.ev_r₂
#print axioms SimpleTwoSided.G21K.ev_r₂
#check @SimpleTwoSided.G21K.rem₁_nonneg
#print axioms SimpleTwoSided.G21K.rem₁_nonneg
#check @SimpleTwoSided.G21K.rem₂_nonneg
#print axioms SimpleTwoSided.G21K.rem₂_nonneg
#check @SimpleTwoSided.G21K.inv_nonneg
#print axioms SimpleTwoSided.G21K.inv_nonneg
#check @SimpleTwoSided.G21K.div₁_nonneg
#print axioms SimpleTwoSided.G21K.div₁_nonneg
#check @SimpleTwoSided.G21K.div₂_nonneg
#print axioms SimpleTwoSided.G21K.div₂_nonneg
#check @SimpleTwoSided.G21K.split_div
#print axioms SimpleTwoSided.G21K.split_div
#check @SimpleTwoSided.G21K.div₁
#print axioms SimpleTwoSided.G21K.div₁
#check @SimpleTwoSided.G21K.div₂
#print axioms SimpleTwoSided.G21K.div₂
#check @SimpleTwoSided.G21K.repair₁
#print axioms SimpleTwoSided.G21K.repair₁
#check @SimpleTwoSided.G21K.repair₂
#print axioms SimpleTwoSided.G21K.repair₂
#check @SimpleTwoSided.G21K.Lead
#print axioms SimpleTwoSided.G21K.Lead
#check @SimpleTwoSided.G21K.strip
#print axioms SimpleTwoSided.G21K.strip
#check @SimpleTwoSided.G21K.factor
#print axioms SimpleTwoSided.G21K.factor
#check @SimpleTwoSided.G21K.of_factor
#print axioms SimpleTwoSided.G21K.of_factor
#check @SimpleTwoSided.G21K.fourth
#print axioms SimpleTwoSided.G21K.fourth
#check @SimpleTwoSided.G21K.low_part
#print axioms SimpleTwoSided.G21K.low_part
#check @SimpleTwoSided.G21K.leadP
#print axioms SimpleTwoSided.G21K.leadP
#check @SimpleTwoSided.G21K.leadT
#print axioms SimpleTwoSided.G21K.leadT
#check @SimpleTwoSided.G21K.cross₂
#print axioms SimpleTwoSided.G21K.cross₂
#check @SimpleTwoSided.G21K.cross_factor
#print axioms SimpleTwoSided.G21K.cross_factor
#check @SimpleTwoSided.G21K.cross_lead
#print axioms SimpleTwoSided.G21K.cross_lead
#check @SimpleTwoSided.G21K.inv_one_at_zero
#print axioms SimpleTwoSided.G21K.inv_one_at_zero
#check @SimpleTwoSided.G21K.at₀₁
#print axioms SimpleTwoSided.G21K.at₀₁
#check @SimpleTwoSided.G21K.at₀₂
#print axioms SimpleTwoSided.G21K.at₀₂
#check @SimpleTwoSided.G21K.at₂₁
#print axioms SimpleTwoSided.G21K.at₂₁
#check @SimpleTwoSided.G21K.at₂₂
#print axioms SimpleTwoSided.G21K.at₂₂
#check @SimpleTwoSided.G21K.cc_row₂
#print axioms SimpleTwoSided.G21K.cc_row₂
#check @SimpleTwoSided.G21K.div_row₂
#print axioms SimpleTwoSided.G21K.div_row₂
#check @SimpleTwoSided.G21K.div_coeff₂_K₁
#print axioms SimpleTwoSided.G21K.div_coeff₂_K₁
#check @SimpleTwoSided.G21K.div_coeff₂_K₂
#print axioms SimpleTwoSided.G21K.div_coeff₂_K₂
#check @SimpleTwoSided.G21K.corrected_nonneg
#print axioms SimpleTwoSided.G21K.corrected_nonneg
#check @SimpleTwoSided.G21K.raw₁
#print axioms SimpleTwoSided.G21K.raw₁
#check @SimpleTwoSided.G21K.raw₂
#print axioms SimpleTwoSided.G21K.raw₂
#check @SimpleTwoSided.G21K.paid₁
#print axioms SimpleTwoSided.G21K.paid₁
#check @SimpleTwoSided.G21K.paid₂
#print axioms SimpleTwoSided.G21K.paid₂
#check @SimpleTwoSided.G21K.First8
#print axioms SimpleTwoSided.G21K.First8
#check @SimpleTwoSided.G21K.witness
#print axioms SimpleTwoSided.G21K.witness
#check @SimpleTwoSided.G21K.values
#print axioms SimpleTwoSided.G21K.values
#check @SimpleTwoSided.G21K.detected
#print axioms SimpleTwoSided.G21K.detected
#check @SimpleTwoSided.G21K.raw_first₁
#print axioms SimpleTwoSided.G21K.raw_first₁
#check @SimpleTwoSided.G21K.raw_first₂
#print axioms SimpleTwoSided.G21K.raw_first₂
#check @SimpleTwoSided.G21K.paid_first₁
#print axioms SimpleTwoSided.G21K.paid_first₁
#check @SimpleTwoSided.G21K.paid_first₂
#print axioms SimpleTwoSided.G21K.paid_first₂
#check @SimpleTwoSided.G21K.first_sum
#print axioms SimpleTwoSided.G21K.first_sum
#check @SimpleTwoSided.G21K.sums_ne
#print axioms SimpleTwoSided.G21K.sums_ne
#check @SimpleTwoSided.G21K.raw_sum
#print axioms SimpleTwoSided.G21K.raw_sum
#check @SimpleTwoSided.G21K.paid_sum
#print axioms SimpleTwoSided.G21K.paid_sum
#check @SimpleTwoSided.G21K.mul_var_nonneg
#print axioms SimpleTwoSided.G21K.mul_var_nonneg
#check @SimpleTwoSided.G21K.outer_nonneg
#print axioms SimpleTwoSided.G21K.outer_nonneg
#check @SimpleTwoSided.G21K.paid_nonneg
#print axioms SimpleTwoSided.G21K.paid_nonneg
#check @SimpleTwoSided.G21K.lin₁
#print axioms SimpleTwoSided.G21K.lin₁
#check @SimpleTwoSided.G21K.lin₂
#print axioms SimpleTwoSided.G21K.lin₂
#check @SimpleTwoSided.G21K.withK
#print axioms SimpleTwoSided.G21K.withK
#check @SimpleTwoSided.G21K.actual
#print axioms SimpleTwoSided.G21K.actual
#check @SimpleTwoSided.G21K.difference
#print axioms SimpleTwoSided.G21K.difference
#check @SimpleTwoSided.G21K.both
#print axioms SimpleTwoSided.G21K.both
#check @SimpleTwoSided.G21K.delta₁
#print axioms SimpleTwoSided.G21K.delta₁
#check @SimpleTwoSided.G21K.delta₂
#print axioms SimpleTwoSided.G21K.delta₂
#check @SimpleTwoSided.G21K.first₁
#print axioms SimpleTwoSided.G21K.first₁
#check @SimpleTwoSided.G21K.first₂
#print axioms SimpleTwoSided.G21K.first₂
#check @SimpleTwoSided.G21K.after_C
#print axioms SimpleTwoSided.G21K.after_C
#check @SimpleTwoSided.G21N.Initial
#print axioms SimpleTwoSided.G21N.Initial
#check @SimpleTwoSided.G21N.Initial.split
#print axioms SimpleTwoSided.G21N.Initial.split
#check @SimpleTwoSided.G21N.Initial.of_split
#print axioms SimpleTwoSided.G21N.Initial.of_split
#check @SimpleTwoSided.G21N.Initial.mul
#print axioms SimpleTwoSided.G21N.Initial.mul
#check @SimpleTwoSided.G21N.Initial.add
#print axioms SimpleTwoSided.G21N.Initial.add
#check @SimpleTwoSided.G21N.Initial.sq
#print axioms SimpleTwoSided.G21N.Initial.sq
#check @SimpleTwoSided.G21N.Initial.at_zero
#print axioms SimpleTwoSided.G21N.Initial.at_zero
#check @SimpleTwoSided.G21N.Initial.exact_order
#print axioms SimpleTwoSided.G21N.Initial.exact_order
#check @SimpleTwoSided.G21N.Initial.shift
#print axioms SimpleTwoSided.G21N.Initial.shift
#check @SimpleTwoSided.G21N.Initial.var
#print axioms SimpleTwoSided.G21N.Initial.var
#check @SimpleTwoSided.G21N.baseTerm
#print axioms SimpleTwoSided.G21N.baseTerm
#check @SimpleTwoSided.G21N.prefactor
#print axioms SimpleTwoSided.G21N.prefactor
#check @SimpleTwoSided.G21N.base_initial
#print axioms SimpleTwoSided.G21N.base_initial
#check @SimpleTwoSided.G21N.trunc_four
#print axioms SimpleTwoSided.G21N.trunc_four
#check @SimpleTwoSided.G21N.part_zero
#print axioms SimpleTwoSided.G21N.part_zero
#check @SimpleTwoSided.G21N.numerator_zero
#print axioms SimpleTwoSided.G21N.numerator_zero
#check @SimpleTwoSided.G21N.quot_zero_four
#print axioms SimpleTwoSided.G21N.quot_zero_four
#check @SimpleTwoSided.G21N.linear_three
#print axioms SimpleTwoSided.G21N.linear_three
#check @SimpleTwoSided.G21N.G_four
#print axioms SimpleTwoSided.G21N.G_four
#check @SimpleTwoSided.G21N.G_initial
#print axioms SimpleTwoSided.G21N.G_initial
#check @SimpleTwoSided.G21N.Initial.part_at
#print axioms SimpleTwoSided.G21N.Initial.part_at
#check @SimpleTwoSided.G21N.Initial.dx_at
#print axioms SimpleTwoSided.G21N.Initial.dx_at
#check @SimpleTwoSided.G21N.P_initial
#print axioms SimpleTwoSided.G21N.P_initial
#check @SimpleTwoSided.G21N.T_initial
#print axioms SimpleTwoSided.G21N.T_initial
#check @SimpleTwoSided.G21N.dx_initial
#print axioms SimpleTwoSided.G21N.dx_initial
#check @SimpleTwoSided.G21N.rationalPart
#print axioms SimpleTwoSided.G21N.rationalPart
#check @SimpleTwoSided.G21N.derivativePart
#print axioms SimpleTwoSided.G21N.derivativePart
#check @SimpleTwoSided.G21N.crossPart
#print axioms SimpleTwoSided.G21N.crossPart
#check @SimpleTwoSided.G21N.quadraticPart
#print axioms SimpleTwoSided.G21N.quadraticPart
#check @SimpleTwoSided.G21N.decomposition
#print axioms SimpleTwoSided.G21N.decomposition
#check @SimpleTwoSided.G21N.rational_initial
#print axioms SimpleTwoSided.G21N.rational_initial
#check @SimpleTwoSided.G21N.derivative_initial
#print axioms SimpleTwoSided.G21N.derivative_initial
#check @SimpleTwoSided.G21N.k1_initial
#print axioms SimpleTwoSided.G21N.k1_initial
#check @SimpleTwoSided.G21N.k2_initial
#print axioms SimpleTwoSided.G21N.k2_initial
#check @SimpleTwoSided.G21N.cross_initial
#print axioms SimpleTwoSided.G21N.cross_initial
#check @SimpleTwoSided.G21N.yz_initial
#print axioms SimpleTwoSided.G21N.yz_initial
#check @SimpleTwoSided.G21N.mixed_initial
#print axioms SimpleTwoSided.G21N.mixed_initial
#check @SimpleTwoSided.G21N.Q_initial
#print axioms SimpleTwoSided.G21N.Q_initial
#check @SimpleTwoSided.G21N.quadratic_initial
#print axioms SimpleTwoSided.G21N.quadratic_initial
#check @SimpleTwoSided.G21N.atOnes
#print axioms SimpleTwoSided.G21N.atOnes
#check @SimpleTwoSided.G21N.initial_values
#print axioms SimpleTwoSided.G21N.initial_values
#check @SimpleTwoSided.G21N.nonzero_of_value
#print axioms SimpleTwoSided.G21N.nonzero_of_value
#check @SimpleTwoSided.G21N.nonzero
#print axioms SimpleTwoSided.G21N.nonzero
#check @SimpleTwoSided.G21N.vanishing
#print axioms SimpleTwoSided.G21N.vanishing
#check @SimpleTwoSided.G21N.exact_orders
#print axioms SimpleTwoSided.G21N.exact_orders
#check @SimpleTwoSided.G21N.Initial.add_higher
#print axioms SimpleTwoSided.G21N.Initial.add_higher
#check @SimpleTwoSided.G21N.numerator_initial
#print axioms SimpleTwoSided.G21N.numerator_initial
#check @SimpleTwoSided.G21N.numerator_order
#print axioms SimpleTwoSided.G21N.numerator_order
#check @SimpleTwoSided.G21N.table
#print axioms SimpleTwoSided.G21N.table
#check @SimpleTwoSided.G21T.cols
#print axioms SimpleTwoSided.G21T.cols
#check @SimpleTwoSided.G21T.col_wt
#print axioms SimpleTwoSided.G21T.col_wt
#check @SimpleTwoSided.G21T.cols_wt
#print axioms SimpleTwoSided.G21T.cols_wt
#check @SimpleTwoSided.G21T.triple_test
#print axioms SimpleTwoSided.G21T.triple_test
#check @SimpleTwoSided.G21T.read_cols
#print axioms SimpleTwoSided.G21T.read_cols
#check @SimpleTwoSided.G21T.cols_poly
#print axioms SimpleTwoSided.G21T.cols_poly
#check @SimpleTwoSided.G21T.subst_cols
#print axioms SimpleTwoSided.G21T.subst_cols
#check @SimpleTwoSided.G21T.sum_cols
#print axioms SimpleTwoSided.G21T.sum_cols
#check @SimpleTwoSided.G21T.rationalPart
#print axioms SimpleTwoSided.G21T.rationalPart
#check @SimpleTwoSided.G21T.crossPart
#print axioms SimpleTwoSided.G21T.crossPart
#check @SimpleTwoSided.G21T.grade_rat
#print axioms SimpleTwoSided.G21T.grade_rat
#check @SimpleTwoSided.G21T.grade_cross
#print axioms SimpleTwoSided.G21T.grade_cross
#check @SimpleTwoSided.G21T.ev_rat
#print axioms SimpleTwoSided.G21T.ev_rat
#check @SimpleTwoSided.G21T.ev_cross
#print axioms SimpleTwoSided.G21T.ev_cross
#check @SimpleTwoSided.G21T.ev_quotient
#print axioms SimpleTwoSided.G21T.ev_quotient
#check @SimpleTwoSided.G21T.low_quotient
#print axioms SimpleTwoSided.G21T.low_quotient
#check @SimpleTwoSided.G21T.linear_row
#print axioms SimpleTwoSided.G21T.linear_row
#check @SimpleTwoSided.G21T.rational_row
#print axioms SimpleTwoSided.G21T.rational_row
#check @SimpleTwoSided.G21T.cross_row
#print axioms SimpleTwoSided.G21T.cross_row
#check @SimpleTwoSided.G21T.split_six
#print axioms SimpleTwoSided.G21T.split_six
#check @SimpleTwoSided.G21T.total_row
#print axioms SimpleTwoSided.G21T.total_row
#check @SimpleTwoSided.G21T.g_four
#print axioms SimpleTwoSided.G21T.g_four
#check @SimpleTwoSided.G21T.derivatives_four
#print axioms SimpleTwoSided.G21T.derivatives_four
#check @SimpleTwoSided.G21T.inv_zero
#print axioms SimpleTwoSided.G21T.inv_zero
#check @SimpleTwoSided.G21T.k_constants
#print axioms SimpleTwoSided.G21T.k_constants
#check @SimpleTwoSided.G21T.first_cross
#print axioms SimpleTwoSided.G21T.first_cross
#check @SimpleTwoSided.G21T.inv_one_coeff
#print axioms SimpleTwoSided.G21T.inv_one_coeff
#check @SimpleTwoSided.G21T.inv_two_coeff
#print axioms SimpleTwoSided.G21T.inv_two_coeff
#check @SimpleTwoSided.G21T.rational_sources
#print axioms SimpleTwoSided.G21T.rational_sources
#check @SimpleTwoSided.G21T.table_six
#print axioms SimpleTwoSided.G21T.table_six
#check @SimpleTwoSided.G21T.signed_six
#print axioms SimpleTwoSided.G21T.signed_six
#check @SimpleTwoSided.G21T.s_six_from_rows
#print axioms SimpleTwoSided.G21T.s_six_from_rows
#check @SimpleTwoSided.G21T.enum_from_rows
#print axioms SimpleTwoSided.G21T.enum_from_rows
#check @SimpleTwoSided.G21T.value_from_rows
#print axioms SimpleTwoSided.G21T.value_from_rows
