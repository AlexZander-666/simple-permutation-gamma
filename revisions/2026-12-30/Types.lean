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
import G21HTriangle
import Seat
import Paper
import Lean
open SimpleTwoSided
example : ∀ n : ℕ, 1 ≤ n → ∃! f : {a : ℕ × ℕ // 2*a.1+a.2 ≤ n-1} → ℕ,
    enumerator n = expansion n (G21H.extend (n:=n) f) := @G21H.triangle
example : ∀ n : ℕ, 1 ≤ n → ∃! f : {a : ℕ × ℕ // 2*a.1+a.2 ≤ n-1} → ℕ,
    enumerator n = expansion n (G21H.extend (n:=n) f) := @Paper.triangle
example : ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g :=
  @G21F.claim_from_rows
example : ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g :=
  @simple_two_sided
example : S = Formal.B S + G21F.ev (G21F.quot3 G21F.G) := G21F.independent_master
example : ∀ n, 4 ≤ n → ∀ i j, 2*i+j ≤ n-1 → 0 ≤ G21.gammaZ n i j :=
  G21F.signed_induction
set_option pp.fullNames true
set_option pp.universes true
set_option pp.maxSteps 5000000
set_option pp.deepTerms true
set_option pp.proofs false
#check @SimpleTwoSided.P
#print axioms SimpleTwoSided.P
#check @SimpleTwoSided.s
#print axioms SimpleTwoSided.s
#check @SimpleTwoSided.t
#print axioms SimpleTwoSided.t
#check @SimpleTwoSided.simple
#print axioms SimpleTwoSided.simple
#check @SimpleTwoSided.desc
#print axioms SimpleTwoSided.desc
#check @SimpleTwoSided.enumerator
#print axioms SimpleTwoSided.enumerator
#check @SimpleTwoSided.basis
#print axioms SimpleTwoSided.basis
#check @SimpleTwoSided.expansion
#print axioms SimpleTwoSided.expansion
#check @SimpleTwoSided.Claim
#print axioms SimpleTwoSided.Claim
#check @SimpleTwoSided.Counterexample
#print axioms SimpleTwoSided.Counterexample
#check @SimpleTwoSided.counterexample_iff
#print axioms SimpleTwoSided.counterexample_iff
#check @SimpleTwoSided.Q
#print axioms SimpleTwoSided.Q
#check @SimpleTwoSided.PS
#print axioms SimpleTwoSided.PS
#check @SimpleTwoSided.u
#print axioms SimpleTwoSided.u
#check @SimpleTwoSided.v
#print axioms SimpleTwoSided.v
#check @SimpleTwoSided.p
#print axioms SimpleTwoSided.p
#check @SimpleTwoSided.y
#print axioms SimpleTwoSided.y
#check @SimpleTwoSided.z
#print axioms SimpleTwoSided.z
#check @SimpleTwoSided.liftP
#print axioms SimpleTwoSided.liftP
#check @SimpleTwoSided.enumQ
#print axioms SimpleTwoSided.enumQ
#check @SimpleTwoSided.allQ
#print axioms SimpleTwoSided.allQ
#check @SimpleTwoSided.small
#print axioms SimpleTwoSided.small
#check @SimpleTwoSided.F
#print axioms SimpleTwoSided.F
#check @SimpleTwoSided.S
#print axioms SimpleTwoSided.S
#check @SimpleTwoSided.du
#print axioms SimpleTwoSided.du
#check @SimpleTwoSided.dv
#print axioms SimpleTwoSided.dv
#check @SimpleTwoSided.Pos
#print axioms SimpleTwoSided.Pos
#check @SimpleTwoSided.BlockGoal
#print axioms SimpleTwoSided.BlockGoal
#check @SimpleTwoSided.GridGoal
#print axioms SimpleTwoSided.GridGoal
#check @SimpleTwoSided.IntegralGoal
#print axioms SimpleTwoSided.IntegralGoal
#check @SimpleTwoSided.SupportGoal
#print axioms SimpleTwoSided.SupportGoal
#check @SimpleTwoSided.LowGoal
#print axioms SimpleTwoSided.LowGoal
#check @SimpleTwoSided.Pos.mul
#print axioms SimpleTwoSided.Pos.mul
#check @SimpleTwoSided.Pos.one
#print axioms SimpleTwoSided.Pos.one
#check @SimpleTwoSided.Pos.p_pos
#print axioms SimpleTwoSided.Pos.p_pos
#check @SimpleTwoSided.Pos.y_pos
#print axioms SimpleTwoSided.Pos.y_pos
#check @SimpleTwoSided.Pos.z_pos
#print axioms SimpleTwoSided.Pos.z_pos
#check @SimpleTwoSided.Pos.nat
#print axioms SimpleTwoSided.Pos.nat
#check @SimpleTwoSided.Pos.pow
#print axioms SimpleTwoSided.Pos.pow
#check @SimpleTwoSided.Pos.sum
#print axioms SimpleTwoSided.Pos.sum
#check @SimpleTwoSided.Kernel.asc_transport
#print axioms SimpleTwoSided.Kernel.asc_transport
#check @SimpleTwoSided.Kernel.desc_transport
#print axioms SimpleTwoSided.Kernel.desc_transport
#check @SimpleTwoSided.Kernel.normalizing_operator
#print axioms SimpleTwoSided.Kernel.normalizing_operator
#check @SimpleTwoSided.Kernel.inverse_jet
#print axioms SimpleTwoSided.Kernel.inverse_jet
#check @SimpleTwoSided.Kernel.shift_product
#print axioms SimpleTwoSided.Kernel.shift_product
#check @SimpleTwoSided.Kernel.size_linear
#print axioms SimpleTwoSided.Kernel.size_linear
#check @SimpleTwoSided.Kernel.denominator
#print axioms SimpleTwoSided.Kernel.denominator
#check @SimpleTwoSided.Kernel.constant_cancel
#print axioms SimpleTwoSided.Kernel.constant_cancel
#check @SimpleTwoSided.Kernel.initial
#print axioms SimpleTwoSided.Kernel.initial
#check @SimpleTwoSided.Kernel.derivative_weight
#print axioms SimpleTwoSided.Kernel.derivative_weight
#check @SimpleTwoSided.Kernel.mixed
#print axioms SimpleTwoSided.Kernel.mixed
#check @SimpleTwoSided.Kernel.square
#print axioms SimpleTwoSided.Kernel.square
#check @SimpleTwoSided.Kernel.absorb_one
#print axioms SimpleTwoSided.Kernel.absorb_one
#check @SimpleTwoSided.Kernel.absorb_two
#print axioms SimpleTwoSided.Kernel.absorb_two
#check @SimpleTwoSided.Kernel.basis_linear
#print axioms SimpleTwoSided.Kernel.basis_linear
#check @SimpleTwoSided.Formal.dx
#print axioms SimpleTwoSided.Formal.dx
#check @SimpleTwoSided.Formal.d
#print axioms SimpleTwoSided.Formal.d
#check @SimpleTwoSided.Formal.coeff_d
#print axioms SimpleTwoSided.Formal.coeff_d
#check @SimpleTwoSided.Formal.d_C
#print axioms SimpleTwoSided.Formal.d_C
#check @SimpleTwoSided.Formal.d_rational
#print axioms SimpleTwoSided.Formal.d_rational
#check @SimpleTwoSided.Formal.d_X
#print axioms SimpleTwoSided.Formal.d_X
#check @SimpleTwoSided.Formal.d_mul
#print axioms SimpleTwoSided.Formal.d_mul
#check @SimpleTwoSided.Formal.d_dx
#print axioms SimpleTwoSided.Formal.d_dx
#check @SimpleTwoSided.Formal.dx_mul
#print axioms SimpleTwoSided.Formal.dx_mul
#check @SimpleTwoSided.Formal.comp
#print axioms SimpleTwoSided.Formal.comp
#check @SimpleTwoSided.Formal.comp_apply
#print axioms SimpleTwoSided.Formal.comp_apply
#check @SimpleTwoSided.Formal.comp_X
#print axioms SimpleTwoSided.Formal.comp_X
#check @SimpleTwoSided.Formal.comp_C
#print axioms SimpleTwoSided.Formal.comp_C
#check @SimpleTwoSided.Formal.dx_comp
#print axioms SimpleTwoSided.Formal.dx_comp
#check @SimpleTwoSided.Formal.err
#print axioms SimpleTwoSided.Formal.err
#check @SimpleTwoSided.Formal.err_shift
#print axioms SimpleTwoSided.Formal.err_shift
#check @SimpleTwoSided.Formal.d_comp
#print axioms SimpleTwoSided.Formal.d_comp
#check @SimpleTwoSided.Formal.Gr
#print axioms SimpleTwoSided.Formal.Gr
#check @SimpleTwoSided.Formal.Gr.zero
#print axioms SimpleTwoSided.Formal.Gr.zero
#check @SimpleTwoSided.Formal.Gr.ofPos
#print axioms SimpleTwoSided.Formal.Gr.ofPos
#check @SimpleTwoSided.Formal.Gr.add
#print axioms SimpleTwoSided.Formal.Gr.add
#check @SimpleTwoSided.Formal.Gr.mul
#print axioms SimpleTwoSided.Formal.Gr.mul
#check @SimpleTwoSided.Formal.Gr.sum
#print axioms SimpleTwoSided.Formal.Gr.sum
#check @SimpleTwoSided.Formal.GP
#print axioms SimpleTwoSided.Formal.GP
#check @SimpleTwoSided.Formal.GP.add
#print axioms SimpleTwoSided.Formal.GP.add
#check @SimpleTwoSided.Formal.GP.mul
#print axioms SimpleTwoSided.Formal.GP.mul
#check @SimpleTwoSided.Formal.GP.const
#print axioms SimpleTwoSided.Formal.GP.const
#check @SimpleTwoSided.Formal.GP.x
#print axioms SimpleTwoSided.Formal.GP.x
#check @SimpleTwoSided.Formal.GP.one
#print axioms SimpleTwoSided.Formal.GP.one
#check @SimpleTwoSided.Formal.GP.cp
#print axioms SimpleTwoSided.Formal.GP.cp
#check @SimpleTwoSided.Formal.GP.cy
#print axioms SimpleTwoSided.Formal.GP.cy
#check @SimpleTwoSided.Formal.GP.cz
#print axioms SimpleTwoSided.Formal.GP.cz
#check @SimpleTwoSided.Formal.GP.nat
#print axioms SimpleTwoSided.Formal.GP.nat
#check @SimpleTwoSided.Formal.GP.two
#print axioms SimpleTwoSided.Formal.GP.two
#check @SimpleTwoSided.Formal.GP.four
#print axioms SimpleTwoSided.Formal.GP.four
#check @SimpleTwoSided.Formal.GP.five
#print axioms SimpleTwoSided.Formal.GP.five
#check @SimpleTwoSided.Formal.GP.six
#print axioms SimpleTwoSided.Formal.GP.six
#check @SimpleTwoSided.Formal.GP.ten
#print axioms SimpleTwoSided.Formal.GP.ten
#check @SimpleTwoSided.Formal.GP.twelve
#print axioms SimpleTwoSided.Formal.GP.twelve
#check @SimpleTwoSided.Formal.GP.pow
#print axioms SimpleTwoSided.Formal.GP.pow
#check @SimpleTwoSided.Formal.GP.deriv
#print axioms SimpleTwoSided.Formal.GP.deriv
#check @SimpleTwoSided.Formal.cut
#print axioms SimpleTwoSided.Formal.cut
#check @SimpleTwoSided.Formal.GP_cut
#print axioms SimpleTwoSided.Formal.GP_cut
#check @SimpleTwoSided.Formal.Agree
#print axioms SimpleTwoSided.Formal.Agree
#check @SimpleTwoSided.Formal.Starts
#print axioms SimpleTwoSided.Formal.Starts
#check @SimpleTwoSided.Formal.Agree.refl
#print axioms SimpleTwoSided.Formal.Agree.refl
#check @SimpleTwoSided.Formal.Agree.cut_eq
#print axioms SimpleTwoSided.Formal.Agree.cut_eq
#check @SimpleTwoSided.Formal.Agree.symm
#print axioms SimpleTwoSided.Formal.Agree.symm
#check @SimpleTwoSided.Formal.Agree.trans
#print axioms SimpleTwoSided.Formal.Agree.trans
#check @SimpleTwoSided.Formal.Agree.mono
#print axioms SimpleTwoSided.Formal.Agree.mono
#check @SimpleTwoSided.Formal.Agree.add
#print axioms SimpleTwoSided.Formal.Agree.add
#check @SimpleTwoSided.Formal.Agree.sub
#print axioms SimpleTwoSided.Formal.Agree.sub
#check @SimpleTwoSided.Formal.Agree.mul
#print axioms SimpleTwoSided.Formal.Agree.mul
#check @SimpleTwoSided.Formal.Agree.left
#print axioms SimpleTwoSided.Formal.Agree.left
#check @SimpleTwoSided.Formal.Agree.right
#print axioms SimpleTwoSided.Formal.Agree.right
#check @SimpleTwoSided.Formal.Agree.delay
#print axioms SimpleTwoSided.Formal.Agree.delay
#check @SimpleTwoSided.Formal.Agree.delayLeft
#print axioms SimpleTwoSided.Formal.Agree.delayLeft
#check @SimpleTwoSided.Formal.Agree.step
#print axioms SimpleTwoSided.Formal.Agree.step
#check @SimpleTwoSided.Formal.Agree.deriv
#print axioms SimpleTwoSided.Formal.Agree.deriv
#check @SimpleTwoSided.Formal.Starts.of_zero
#print axioms SimpleTwoSided.Formal.Starts.of_zero
#check @SimpleTwoSided.Formal.Starts.coeff0
#print axioms SimpleTwoSided.Formal.Starts.coeff0
#check @SimpleTwoSided.Formal.Starts.mono
#print axioms SimpleTwoSided.Formal.Starts.mono
#check @SimpleTwoSided.Formal.Starts.sub
#print axioms SimpleTwoSided.Formal.Starts.sub
#check @SimpleTwoSided.Formal.Starts.cut_eq
#print axioms SimpleTwoSided.Formal.Starts.cut_eq
#check @SimpleTwoSided.Formal.Starts.mul
#print axioms SimpleTwoSided.Formal.Starts.mul
#check @SimpleTwoSided.Formal.Starts.left
#print axioms SimpleTwoSided.Formal.Starts.left
#check @SimpleTwoSided.Formal.Starts.xpow
#print axioms SimpleTwoSided.Formal.Starts.xpow
#check @SimpleTwoSided.Formal.Starts.deriv
#print axioms SimpleTwoSided.Formal.Starts.deriv
#check @SimpleTwoSided.Formal.D
#print axioms SimpleTwoSided.Formal.D
#check @SimpleTwoSided.Formal.moment
#print axioms SimpleTwoSided.Formal.moment
#check @SimpleTwoSided.Formal.linear
#print axioms SimpleTwoSided.Formal.linear
#check @SimpleTwoSided.Formal.LinearGoal
#print axioms SimpleTwoSided.Formal.LinearGoal
#check @SimpleTwoSided.Formal.linear_scale
#print axioms SimpleTwoSided.Formal.linear_scale
#check @SimpleTwoSided.Formal.desc_id
#print axioms SimpleTwoSided.Formal.desc_id
#check @SimpleTwoSided.Formal.all_subsingleton
#print axioms SimpleTwoSided.Formal.all_subsingleton
#check @SimpleTwoSided.Formal.F_zero
#print axioms SimpleTwoSided.Formal.F_zero
#check @SimpleTwoSided.Formal.F_one
#print axioms SimpleTwoSided.Formal.F_one
#check @SimpleTwoSided.Formal.H
#print axioms SimpleTwoSided.Formal.H
#check @SimpleTwoSided.Formal.H_zero
#print axioms SimpleTwoSided.Formal.H_zero
#check @SimpleTwoSided.Formal.FH
#print axioms SimpleTwoSided.Formal.FH
#check @SimpleTwoSided.Formal.HF
#print axioms SimpleTwoSided.Formal.HF
#check @SimpleTwoSided.Formal.blocks_inv
#print axioms SimpleTwoSided.Formal.blocks_inv
#check @SimpleTwoSided.Formal.coeff_G
#print axioms SimpleTwoSided.Formal.coeff_G
#check @SimpleTwoSided.Formal.E
#print axioms SimpleTwoSided.Formal.E
#check @SimpleTwoSided.Formal.coeff_E
#print axioms SimpleTwoSided.Formal.coeff_E
#check @SimpleTwoSided.Formal.d_one
#print axioms SimpleTwoSided.Formal.d_one
#check @SimpleTwoSided.Formal.eqrhs
#print axioms SimpleTwoSided.Formal.eqrhs
#check @SimpleTwoSided.Formal.series_grid
#print axioms SimpleTwoSided.Formal.series_grid
#check @SimpleTwoSided.Formal.grid_pde
#print axioms SimpleTwoSided.Formal.grid_pde
#check @SimpleTwoSided.Formal.W
#print axioms SimpleTwoSided.Formal.W
#check @SimpleTwoSided.Formal.Wr
#print axioms SimpleTwoSided.Formal.Wr
#check @SimpleTwoSided.Formal.deriv_recip
#print axioms SimpleTwoSided.Formal.deriv_recip
#check @SimpleTwoSided.Formal.dxW
#print axioms SimpleTwoSided.Formal.dxW
#check @SimpleTwoSided.Formal.diW
#print axioms SimpleTwoSided.Formal.diW
#check @SimpleTwoSided.Formal.comp_deriv
#print axioms SimpleTwoSided.Formal.comp_deriv
#check @SimpleTwoSided.Formal.jet_first
#print axioms SimpleTwoSided.Formal.jet_first
#check @SimpleTwoSided.Formal.jet_size
#print axioms SimpleTwoSided.Formal.jet_size
#check @SimpleTwoSided.Formal.jet_cross
#print axioms SimpleTwoSided.Formal.jet_cross
#check @SimpleTwoSided.Formal.jet_mixed
#print axioms SimpleTwoSided.Formal.jet_mixed
#check @SimpleTwoSided.Formal.M
#print axioms SimpleTwoSided.Formal.M
#check @SimpleTwoSided.Formal.L
#print axioms SimpleTwoSided.Formal.L
#check @SimpleTwoSided.Formal.mom
#print axioms SimpleTwoSided.Formal.mom
#check @SimpleTwoSided.Formal.jet_algebra
#print axioms SimpleTwoSided.Formal.jet_algebra
#check @SimpleTwoSided.Formal.inverse_pde
#print axioms SimpleTwoSided.Formal.inverse_pde
#check @SimpleTwoSided.Grid.Weak
#print axioms SimpleTwoSided.Grid.Weak
#check @SimpleTwoSided.Grid.toSym
#print axioms SimpleTwoSided.Grid.toSym
#check @SimpleTwoSided.Grid.card_weak
#print axioms SimpleTwoSided.Grid.card_weak
#check @SimpleTwoSided.Grid.Good
#print axioms SimpleTwoSided.Grid.Good
#check @SimpleTwoSided.Grid.Labels
#print axioms SimpleTwoSided.Grid.Labels
#check @SimpleTwoSided.Grid.Data
#print axioms SimpleTwoSided.Grid.Data
#check @SimpleTwoSided.Grid.encode
#print axioms SimpleTwoSided.Grid.encode
#check @SimpleTwoSided.Grid.rows
#print axioms SimpleTwoSided.Grid.rows
#check @SimpleTwoSided.Grid.cols
#print axioms SimpleTwoSided.Grid.cols
#check @SimpleTwoSided.Grid.decode
#print axioms SimpleTwoSided.Grid.decode
#check @SimpleTwoSided.Grid.data_ext
#print axioms SimpleTwoSided.Grid.data_ext
#check @SimpleTwoSided.Grid.decode_encode
#print axioms SimpleTwoSided.Grid.decode_encode
#check @SimpleTwoSided.Grid.encode_decode
#print axioms SimpleTwoSided.Grid.encode_decode
#check @SimpleTwoSided.Grid.card_grid
#print axioms SimpleTwoSided.Grid.card_grid
#check @SimpleTwoSided.Grid.cuts
#print axioms SimpleTwoSided.Grid.cuts
#check @SimpleTwoSided.Grid.before
#print axioms SimpleTwoSided.Grid.before
#check @SimpleTwoSided.Grid.before_le
#print axioms SimpleTwoSided.Grid.before_le
#check @SimpleTwoSided.Grid.before_zero
#print axioms SimpleTwoSided.Grid.before_zero
#check @SimpleTwoSided.Grid.before_last
#print axioms SimpleTwoSided.Grid.before_last
#check @SimpleTwoSided.Grid.before_succ
#print axioms SimpleTwoSided.Grid.before_succ
#check @SimpleTwoSided.Grid.good_strict
#print axioms SimpleTwoSided.Grid.good_strict
#check @SimpleTwoSided.Grid.good_shift
#print axioms SimpleTwoSided.Grid.good_shift
#check @SimpleTwoSided.Grid.admissible
#print axioms SimpleTwoSided.Grid.admissible
#check @SimpleTwoSided.Grid.labelEquiv
#print axioms SimpleTwoSided.Grid.labelEquiv
#check @SimpleTwoSided.Grid.card_labels
#print axioms SimpleTwoSided.Grid.card_labels
#check @SimpleTwoSided.Grid.grid_count
#print axioms SimpleTwoSided.Grid.grid_count
#check @SimpleTwoSided.Grid.w
#print axioms SimpleTwoSided.Grid.w
#check @SimpleTwoSided.Grid.w_zero
#print axioms SimpleTwoSided.Grid.w_zero
#check @SimpleTwoSided.Grid.w_succ
#print axioms SimpleTwoSided.Grid.w_succ
#check @SimpleTwoSided.Grid.w_pred
#print axioms SimpleTwoSided.Grid.w_pred
#check @SimpleTwoSided.Grid.w_tail
#print axioms SimpleTwoSided.Grid.w_tail
#check @SimpleTwoSided.Grid.w_mul
#print axioms SimpleTwoSided.Grid.w_mul
#check @SimpleTwoSided.Grid.w_operator
#print axioms SimpleTwoSided.Grid.w_operator
#check @SimpleTwoSided.Grid.w_labels
#print axioms SimpleTwoSided.Grid.w_labels
#check @SimpleTwoSided.Grid.grid_multiplier
#print axioms SimpleTwoSided.Grid.grid_multiplier
#check @SimpleTwoSided.Grid.T
#print axioms SimpleTwoSided.Grid.T
#check @SimpleTwoSided.Grid.T_mono
#print axioms SimpleTwoSided.Grid.T_mono
#check @SimpleTwoSided.Grid.T_pow
#print axioms SimpleTwoSided.Grid.T_pow
#check @SimpleTwoSided.Grid.T_grid
#print axioms SimpleTwoSided.Grid.T_grid
#check @SimpleTwoSided.Grid.T_delta
#print axioms SimpleTwoSided.Grid.T_delta
#check @SimpleTwoSided.Grid.T_sub_left
#print axioms SimpleTwoSided.Grid.T_sub_left
#check @SimpleTwoSided.Grid.T_sub_right
#print axioms SimpleTwoSided.Grid.T_sub_right
#check @SimpleTwoSided.Grid.recover
#print axioms SimpleTwoSided.Grid.recover
#check @SimpleTwoSided.Grid.T_injective
#print axioms SimpleTwoSided.Grid.T_injective
#check @SimpleTwoSided.Grid.step
#print axioms SimpleTwoSided.Grid.step
#check @SimpleTwoSided.Grid.step_add
#print axioms SimpleTwoSided.Grid.step_add
#check @SimpleTwoSided.Grid.T_nat
#print axioms SimpleTwoSided.Grid.T_nat
#check @SimpleTwoSided.Grid.T_step_mono
#print axioms SimpleTwoSided.Grid.T_step_mono
#check @SimpleTwoSided.Grid.T_u
#print axioms SimpleTwoSided.Grid.T_u
#check @SimpleTwoSided.Grid.T_v
#print axioms SimpleTwoSided.Grid.T_v
#check @SimpleTwoSided.Grid.T_step_u
#print axioms SimpleTwoSided.Grid.T_step_u
#check @SimpleTwoSided.Grid.T_step_v
#print axioms SimpleTwoSided.Grid.T_step_v
#check @SimpleTwoSided.Grid.T_diff_u
#print axioms SimpleTwoSided.Grid.T_diff_u
#check @SimpleTwoSided.Grid.T_diff_v
#print axioms SimpleTwoSided.Grid.T_diff_v
#check @SimpleTwoSided.Grid.step_compose
#print axioms SimpleTwoSided.Grid.step_compose
#check @SimpleTwoSided.Grid.main
#print axioms SimpleTwoSided.Grid.main
#check @SimpleTwoSided.Formal.B
#print axioms SimpleTwoSided.Formal.B
#check @SimpleTwoSided.Formal.B_zero
#print axioms SimpleTwoSided.Formal.B_zero
#check @SimpleTwoSided.Formal.coeff_B
#print axioms SimpleTwoSided.Formal.coeff_B
#check @SimpleTwoSided.Formal.B_sub
#print axioms SimpleTwoSided.Formal.B_sub
#check @SimpleTwoSided.Formal.coeff_L
#print axioms SimpleTwoSided.Formal.coeff_L
#check @SimpleTwoSided.Formal.T
#print axioms SimpleTwoSided.Formal.T
#check @SimpleTwoSided.Formal.dx_B
#print axioms SimpleTwoSided.Formal.dx_B
#check @SimpleTwoSided.Formal.M_zero
#print axioms SimpleTwoSided.Formal.M_zero
#check @SimpleTwoSided.Formal.integrated
#print axioms SimpleTwoSided.Formal.integrated
#check @SimpleTwoSided.Formal.inverse_equation
#print axioms SimpleTwoSided.Formal.inverse_equation
#check @SimpleTwoSided.Formal.geom
#print axioms SimpleTwoSided.Formal.geom
#check @SimpleTwoSided.Formal.geom_mul
#print axioms SimpleTwoSided.Formal.geom_mul
#check @SimpleTwoSided.Formal.dx_geom
#print axioms SimpleTwoSided.Formal.dx_geom
#check @SimpleTwoSided.Formal.d_geom
#print axioms SimpleTwoSided.Formal.d_geom
#check @SimpleTwoSided.Formal.coeff_geom_sq
#print axioms SimpleTwoSided.Formal.coeff_geom_sq
#check @SimpleTwoSided.Formal.R
#print axioms SimpleTwoSided.Formal.R
#check @SimpleTwoSided.Formal.A
#print axioms SimpleTwoSided.Formal.A
#check @SimpleTwoSided.Formal.den
#print axioms SimpleTwoSided.Formal.den
#check @SimpleTwoSided.Formal.A_mul_R
#print axioms SimpleTwoSided.Formal.A_mul_R
#check @SimpleTwoSided.Formal.A_ne
#print axioms SimpleTwoSided.Formal.A_ne
#check @SimpleTwoSided.Formal.H_eq
#print axioms SimpleTwoSided.Formal.H_eq
#check @SimpleTwoSided.Formal.dx_R
#print axioms SimpleTwoSided.Formal.dx_R
#check @SimpleTwoSided.Formal.A_dx_R
#print axioms SimpleTwoSided.Formal.A_dx_R
#check @SimpleTwoSided.Formal.d_R
#print axioms SimpleTwoSided.Formal.d_R
#check @SimpleTwoSided.Formal.L_R
#print axioms SimpleTwoSided.Formal.L_R
#check @SimpleTwoSided.Formal.L_R0
#print axioms SimpleTwoSided.Formal.L_R0
#check @SimpleTwoSided.Formal.L_R1
#print axioms SimpleTwoSided.Formal.L_R1
#check @SimpleTwoSided.Formal.linear_add
#print axioms SimpleTwoSided.Formal.linear_add
#check @SimpleTwoSided.Formal.linear_const
#print axioms SimpleTwoSided.Formal.linear_const
#check @SimpleTwoSided.Formal.along
#print axioms SimpleTwoSided.Formal.along
#check @SimpleTwoSided.Formal.along_mixed
#print axioms SimpleTwoSided.Formal.along_mixed
#check @SimpleTwoSided.Formal.linear_negp
#print axioms SimpleTwoSided.Formal.linear_negp
#check @SimpleTwoSided.Formal.R_coeff
#print axioms SimpleTwoSided.Formal.R_coeff
#check @SimpleTwoSided.Formal.R_first
#print axioms SimpleTwoSided.Formal.R_first
#check @SimpleTwoSided.Formal.R_tail
#print axioms SimpleTwoSided.Formal.R_tail
#check @SimpleTwoSided.Formal.correction
#print axioms SimpleTwoSided.Formal.correction
#check @SimpleTwoSided.Formal.Z
#print axioms SimpleTwoSided.Formal.Z
#check @SimpleTwoSided.Formal.J
#print axioms SimpleTwoSided.Formal.J
#check @SimpleTwoSided.Formal.J0
#print axioms SimpleTwoSided.Formal.J0
#check @SimpleTwoSided.Formal.J1
#print axioms SimpleTwoSided.Formal.J1
#check @SimpleTwoSided.Formal.base0
#print axioms SimpleTwoSided.Formal.base0
#check @SimpleTwoSided.Formal.base1
#print axioms SimpleTwoSided.Formal.base1
#check @SimpleTwoSided.Formal.mix
#print axioms SimpleTwoSided.Formal.mix
#check @SimpleTwoSided.Formal.geom_one
#print axioms SimpleTwoSided.Formal.geom_one
#check @SimpleTwoSided.Formal.AA
#print axioms SimpleTwoSided.Formal.AA
#check @SimpleTwoSided.Formal.AB
#print axioms SimpleTwoSided.Formal.AB
#check @SimpleTwoSided.Formal.AAB
#print axioms SimpleTwoSided.Formal.AAB
#check @SimpleTwoSided.Formal.A_J
#print axioms SimpleTwoSided.Formal.A_J
#check @SimpleTwoSided.Formal.A_initial
#print axioms SimpleTwoSided.Formal.A_initial
#check @SimpleTwoSided.Formal.A_cross
#print axioms SimpleTwoSided.Formal.A_cross
#check @SimpleTwoSided.Formal.L_sub
#print axioms SimpleTwoSided.Formal.L_sub
#check @SimpleTwoSided.Formal.after_inverse
#print axioms SimpleTwoSided.Formal.after_inverse
#check @SimpleTwoSided.Formal.reduced
#print axioms SimpleTwoSided.Formal.reduced
#check @SimpleTwoSided.Grid.Split
#print axioms SimpleTwoSided.Grid.Split
#check @SimpleTwoSided.Grid.component_mul
#print axioms SimpleTwoSided.Grid.component_mul
#check @SimpleTwoSided.Grid.Split.add
#print axioms SimpleTwoSided.Grid.Split.add
#check @SimpleTwoSided.Grid.Split.mul
#print axioms SimpleTwoSided.Grid.Split.mul
#check @SimpleTwoSided.Grid.split_const
#print axioms SimpleTwoSided.Grid.split_const
#check @SimpleTwoSided.Grid.Split.pow
#print axioms SimpleTwoSided.Grid.Split.pow
#check @SimpleTwoSided.Grid.split_p
#print axioms SimpleTwoSided.Grid.split_p
#check @SimpleTwoSided.Grid.split_y
#print axioms SimpleTwoSided.Grid.split_y
#check @SimpleTwoSided.Grid.split_z
#print axioms SimpleTwoSided.Grid.split_z
#check @SimpleTwoSided.Grid.split_term
#print axioms SimpleTwoSided.Grid.split_term
#check @SimpleTwoSided.Blocks.Perm
#print axioms SimpleTwoSided.Blocks.Perm
#check @SimpleTwoSided.Blocks.Proj
#print axioms SimpleTwoSided.Blocks.Proj
#check @SimpleTwoSided.Blocks.Proj.ident
#print axioms SimpleTwoSided.Blocks.Proj.ident
#check @SimpleTwoSided.Blocks.Proj.comp
#print axioms SimpleTwoSided.Blocks.Proj.comp
#check @SimpleTwoSided.Blocks.Proj.inv
#print axioms SimpleTwoSided.Blocks.Proj.inv
#check @SimpleTwoSided.Blocks.Proj.le
#print axioms SimpleTwoSided.Blocks.Proj.le
#check @SimpleTwoSided.Blocks.induced
#print axioms SimpleTwoSided.Blocks.induced
#check @SimpleTwoSided.Blocks.rank_eq
#print axioms SimpleTwoSided.Blocks.rank_eq
#check @SimpleTwoSided.Blocks.inside
#print axioms SimpleTwoSided.Blocks.inside
#check @SimpleTwoSided.Blocks.compress
#print axioms SimpleTwoSided.Blocks.compress
#check @SimpleTwoSided.Blocks.compress_mono
#print axioms SimpleTwoSided.Blocks.compress_mono
#check @SimpleTwoSided.Blocks.compress_surj
#print axioms SimpleTwoSided.Blocks.compress_surj
#check @SimpleTwoSided.Blocks.compress_eq
#print axioms SimpleTwoSided.Blocks.compress_eq
#check @SimpleTwoSided.Blocks.min_simple
#print axioms SimpleTwoSided.Blocks.min_simple
#check @SimpleTwoSided.Blocks.exists_simple
#print axioms SimpleTwoSided.Blocks.exists_simple
#check @SimpleTwoSided.Blocks.touch
#print axioms SimpleTwoSided.Blocks.touch
#check @SimpleTwoSided.Blocks.mem_touch
#print axioms SimpleTwoSided.Blocks.mem_touch
#check @SimpleTwoSided.Blocks.touch_interval
#print axioms SimpleTwoSided.Blocks.touch_interval
#check @SimpleTwoSided.Blocks.interval_form
#print axioms SimpleTwoSided.Blocks.interval_form
#check @SimpleTwoSided.Blocks.simple_touched
#print axioms SimpleTwoSided.Blocks.simple_touched
#check @SimpleTwoSided.Blocks.extreme
#print axioms SimpleTwoSided.Blocks.extreme
#check @SimpleTwoSided.Blocks.remove_extreme
#print axioms SimpleTwoSided.Blocks.remove_extreme
#check @SimpleTwoSided.Blocks.no_corners
#print axioms SimpleTwoSided.Blocks.no_corners
#check @SimpleTwoSided.Blocks.simple_ne_three
#print axioms SimpleTwoSided.Blocks.simple_ne_three
#check @SimpleTwoSided.Blocks.touch_extreme
#print axioms SimpleTwoSided.Blocks.touch_extreme
#check @SimpleTwoSided.Blocks.Proj.touch_iff
#print axioms SimpleTwoSided.Blocks.Proj.touch_iff
#check @SimpleTwoSided.Blocks.Proj.fiber_le
#print axioms SimpleTwoSided.Blocks.Proj.fiber_le
#check @SimpleTwoSided.Blocks.Proj.unique
#print axioms SimpleTwoSided.Blocks.Proj.unique
#check @SimpleTwoSided.Blocks.Proj.unique_perm
#print axioms SimpleTwoSided.Blocks.Proj.unique_perm
#check @SimpleTwoSided.Blocks.Slots
#print axioms SimpleTwoSided.Blocks.Slots
#check @SimpleTwoSided.Blocks.Patterns
#print axioms SimpleTwoSided.Blocks.Patterns
#check @SimpleTwoSided.Blocks.one
#print axioms SimpleTwoSided.Blocks.one
#check @SimpleTwoSided.Blocks.Layout
#print axioms SimpleTwoSided.Blocks.Layout
#check @SimpleTwoSided.Blocks.Layout.equiv
#print axioms SimpleTwoSided.Blocks.Layout.equiv
#check @SimpleTwoSided.Blocks.Layout.size
#print axioms SimpleTwoSided.Blocks.Layout.size
#check @SimpleTwoSided.Blocks.Layout.rank
#print axioms SimpleTwoSided.Blocks.Layout.rank
#check @SimpleTwoSided.Blocks.Layout.rank_put
#print axioms SimpleTwoSided.Blocks.Layout.rank_put
#check @SimpleTwoSided.Blocks.Layout.ranks
#print axioms SimpleTwoSided.Blocks.Layout.ranks
#check @SimpleTwoSided.Blocks.Layout.mono
#print axioms SimpleTwoSided.Blocks.Layout.mono
#check @SimpleTwoSided.Blocks.Layout.has
#print axioms SimpleTwoSided.Blocks.Layout.has
#check @SimpleTwoSided.Blocks.Layout.fiber
#print axioms SimpleTwoSided.Blocks.Layout.fiber
#check @SimpleTwoSided.Blocks.Layout.size_eq
#print axioms SimpleTwoSided.Blocks.Layout.size_eq
#check @SimpleTwoSided.Blocks.Layout.unique
#print axioms SimpleTwoSided.Blocks.Layout.unique
#check @SimpleTwoSided.Blocks.Layout.build
#print axioms SimpleTwoSided.Blocks.Layout.build
#check @SimpleTwoSided.Blocks.Layout.ofFiber
#print axioms SimpleTwoSided.Blocks.Layout.ofFiber
#check @SimpleTwoSided.Blocks.Diagram
#print axioms SimpleTwoSided.Blocks.Diagram
#check @SimpleTwoSided.Blocks.Diagram.proj
#print axioms SimpleTwoSided.Blocks.Diagram.proj
#check @SimpleTwoSided.Blocks.Diagram.proj_put
#print axioms SimpleTwoSided.Blocks.Diagram.proj_put
#check @SimpleTwoSided.Blocks.Diagram.unique_perm
#print axioms SimpleTwoSided.Blocks.Diagram.unique_perm
#check @SimpleTwoSided.Blocks.Diagram.unique_pattern
#print axioms SimpleTwoSided.Blocks.Diagram.unique_pattern
#check @SimpleTwoSided.Blocks.Diagram.inflate
#print axioms SimpleTwoSided.Blocks.Diagram.inflate
#check @SimpleTwoSided.Blocks.Diagram.extract
#print axioms SimpleTwoSided.Blocks.Diagram.extract
#check @SimpleTwoSided.Blocks.step
#print axioms SimpleTwoSided.Blocks.step
#check @SimpleTwoSided.Blocks.count
#print axioms SimpleTwoSided.Blocks.count
#check @SimpleTwoSided.Blocks.sum_count
#print axioms SimpleTwoSided.Blocks.sum_count
#check @SimpleTwoSided.Blocks.next_iff
#print axioms SimpleTwoSided.Blocks.next_iff
#check @SimpleTwoSided.Blocks.Layout.inside_next
#print axioms SimpleTwoSided.Blocks.Layout.inside_next
#check @SimpleTwoSided.Blocks.Layout.last_le
#print axioms SimpleTwoSided.Blocks.Layout.last_le
#check @SimpleTwoSided.Blocks.Layout.outside_next
#print axioms SimpleTwoSided.Blocks.Layout.outside_next
#check @SimpleTwoSided.Blocks.Layout.next_rank
#print axioms SimpleTwoSided.Blocks.Layout.next_rank
#check @SimpleTwoSided.Blocks.Layout.compare
#print axioms SimpleTwoSided.Blocks.Layout.compare
#check @SimpleTwoSided.Blocks.count_inside
#print axioms SimpleTwoSided.Blocks.count_inside
#check @SimpleTwoSided.Blocks.count_outside
#print axioms SimpleTwoSided.Blocks.count_outside
#check @SimpleTwoSided.Blocks.desc_layout
#print axioms SimpleTwoSided.Blocks.desc_layout
#check @SimpleTwoSided.Blocks.Diagram.desc_eq
#print axioms SimpleTwoSided.Blocks.Diagram.desc_eq
#check @SimpleTwoSided.Blocks.Diagram.inverse_desc_eq
#print axioms SimpleTwoSided.Blocks.Diagram.inverse_desc_eq
#check @SimpleTwoSided.Blocks.wt
#print axioms SimpleTwoSided.Blocks.wt
#check @SimpleTwoSided.Blocks.Diagram.weight
#print axioms SimpleTwoSided.Blocks.Diagram.weight
#check @SimpleTwoSided.Blocks.Cut
#print axioms SimpleTwoSided.Blocks.Cut
#check @SimpleTwoSided.Blocks.splitAt
#print axioms SimpleTwoSided.Blocks.splitAt
#check @SimpleTwoSided.Blocks.first
#print axioms SimpleTwoSided.Blocks.first
#check @SimpleTwoSided.Blocks.bin
#print axioms SimpleTwoSided.Blocks.bin
#check @SimpleTwoSided.Blocks.mem_first
#print axioms SimpleTwoSided.Blocks.mem_first
#check @SimpleTwoSided.Blocks.Proj.cut
#print axioms SimpleTwoSided.Blocks.Proj.cut
#check @SimpleTwoSided.Blocks.Cut.exists_proj
#print axioms SimpleTwoSided.Blocks.Cut.exists_proj
#check @SimpleTwoSided.Blocks.Cut.nested
#print axioms SimpleTwoSided.Blocks.Cut.nested
#check @SimpleTwoSided.Blocks.Cut.same
#print axioms SimpleTwoSided.Blocks.Cut.same
#check @SimpleTwoSided.Blocks.Diagram.head_iff
#print axioms SimpleTwoSided.Blocks.Diagram.head_iff
#check @SimpleTwoSided.Blocks.Diagram.head_order
#print axioms SimpleTwoSided.Blocks.Diagram.head_order
#check @SimpleTwoSided.Blocks.Diagram.smaller
#print axioms SimpleTwoSided.Blocks.Diagram.smaller
#check @SimpleTwoSided.Blocks.minimal_binary
#print axioms SimpleTwoSided.Blocks.minimal_binary
#check @SimpleTwoSided.Blocks.binary_unique
#print axioms SimpleTwoSided.Blocks.binary_unique
#check @SimpleTwoSided.Blocks.large_not_binary
#print axioms SimpleTwoSided.Blocks.large_not_binary
#check @SimpleTwoSided.Blocks.Test
#print axioms SimpleTwoSided.Blocks.Test
#check @SimpleTwoSided.Blocks.series
#print axioms SimpleTwoSided.Blocks.series
#check @SimpleTwoSided.Blocks.allT
#print axioms SimpleTwoSided.Blocks.allT
#check @SimpleTwoSided.Blocks.Allowed
#print axioms SimpleTwoSided.Blocks.Allowed
#check @SimpleTwoSided.Blocks.locus
#print axioms SimpleTwoSided.Blocks.locus
#check @SimpleTwoSided.Blocks.assembled
#print axioms SimpleTwoSided.Blocks.assembled
#check @SimpleTwoSided.Blocks.Rigid
#print axioms SimpleTwoSided.Blocks.Rigid
#check @SimpleTwoSided.Blocks.coeff_series
#print axioms SimpleTwoSided.Blocks.coeff_series
#check @SimpleTwoSided.Blocks.series_all
#print axioms SimpleTwoSided.Blocks.series_all
#check @SimpleTwoSided.Blocks.sum_event
#print axioms SimpleTwoSided.Blocks.sum_event
#check @SimpleTwoSided.Blocks.weight_to_diagram
#print axioms SimpleTwoSided.Blocks.weight_to_diagram
#check @SimpleTwoSided.Blocks.count_patterns
#print axioms SimpleTwoSided.Blocks.count_patterns
#check @SimpleTwoSided.Blocks.count_lengths
#print axioms SimpleTwoSided.Blocks.count_lengths
#check @SimpleTwoSided.Blocks.coeff_assembly
#print axioms SimpleTwoSided.Blocks.coeff_assembly
#check @SimpleTwoSided.Blocks.rigid_simple
#print axioms SimpleTwoSided.Blocks.rigid_simple
#check @SimpleTwoSided.Blocks.assembled_all
#print axioms SimpleTwoSided.Blocks.assembled_all
#check @SimpleTwoSided.Blocks.count_simple
#print axioms SimpleTwoSided.Blocks.count_simple
#check @SimpleTwoSided.Blocks.up
#print axioms SimpleTwoSided.Blocks.up
#check @SimpleTwoSided.Blocks.down
#print axioms SimpleTwoSided.Blocks.down
#check @SimpleTwoSided.Blocks.up_ne_down
#print axioms SimpleTwoSided.Blocks.up_ne_down
#check @SimpleTwoSided.Blocks.binary_cases
#print axioms SimpleTwoSided.Blocks.binary_cases
#check @SimpleTwoSided.Blocks.up_weight
#print axioms SimpleTwoSided.Blocks.up_weight
#check @SimpleTwoSided.Blocks.down_weight
#print axioms SimpleTwoSided.Blocks.down_weight
#check @SimpleTwoSided.Blocks.indec
#print axioms SimpleTwoSided.Blocks.indec
#check @SimpleTwoSided.Blocks.decomp
#print axioms SimpleTwoSided.Blocks.decomp
#check @SimpleTwoSided.Blocks.side
#print axioms SimpleTwoSided.Blocks.side
#check @SimpleTwoSided.Blocks.split_size
#print axioms SimpleTwoSided.Blocks.split_size
#check @SimpleTwoSided.Blocks.side_allowed
#print axioms SimpleTwoSided.Blocks.side_allowed
#check @SimpleTwoSided.Blocks.rigid_side
#print axioms SimpleTwoSided.Blocks.rigid_side
#check @SimpleTwoSided.Blocks.side_assembly
#print axioms SimpleTwoSided.Blocks.side_assembly
#check @SimpleTwoSided.Blocks.binary_product
#print axioms SimpleTwoSided.Blocks.binary_product
#check @SimpleTwoSided.Blocks.binary_partition
#print axioms SimpleTwoSided.Blocks.binary_partition
#check @SimpleTwoSided.Blocks.binary_recurrence
#print axioms SimpleTwoSided.Blocks.binary_recurrence
#check @SimpleTwoSided.Blocks.root
#print axioms SimpleTwoSided.Blocks.root
#check @SimpleTwoSided.Blocks.large
#print axioms SimpleTwoSided.Blocks.large
#check @SimpleTwoSided.Blocks.root_unique
#print axioms SimpleTwoSided.Blocks.root_unique
#check @SimpleTwoSided.Blocks.root_shape
#print axioms SimpleTwoSided.Blocks.root_shape
#check @SimpleTwoSided.Blocks.root_size
#print axioms SimpleTwoSided.Blocks.root_size
#check @SimpleTwoSided.Blocks.root_order
#print axioms SimpleTwoSided.Blocks.root_order
#check @SimpleTwoSided.Blocks.enumQ_eq
#print axioms SimpleTwoSided.Blocks.enumQ_eq
#check @SimpleTwoSided.Blocks.count_roots
#print axioms SimpleTwoSided.Blocks.count_roots
#check @SimpleTwoSided.Blocks.coeff_SF
#print axioms SimpleTwoSided.Blocks.coeff_SF
#check @SimpleTwoSided.Blocks.large_substitution
#print axioms SimpleTwoSided.Blocks.large_substitution
#check @SimpleTwoSided.Blocks.singleT
#print axioms SimpleTwoSided.Blocks.singleT
#check @SimpleTwoSided.Blocks.one_weight
#print axioms SimpleTwoSided.Blocks.one_weight
#check @SimpleTwoSided.Blocks.series_single
#print axioms SimpleTwoSided.Blocks.series_single
#check @SimpleTwoSided.Blocks.alternatives
#print axioms SimpleTwoSided.Blocks.alternatives
#check @SimpleTwoSided.Blocks.disjoint_binary
#print axioms SimpleTwoSided.Blocks.disjoint_binary
#check @SimpleTwoSided.Blocks.disjoint_large
#print axioms SimpleTwoSided.Blocks.disjoint_large
#check @SimpleTwoSided.Blocks.partition_term
#print axioms SimpleTwoSided.Blocks.partition_term
#check @SimpleTwoSided.Blocks.partition_all
#print axioms SimpleTwoSided.Blocks.partition_all
#check @SimpleTwoSided.Blocks.eliminated
#print axioms SimpleTwoSided.Blocks.eliminated
#check @SimpleTwoSided.Blocks.main
#print axioms SimpleTwoSided.Blocks.main
#check @SimpleTwoSided.Bridge.Cert.W
#print axioms SimpleTwoSided.Bridge.Cert.W
#check @SimpleTwoSided.Bridge.Cert.Up
#print axioms SimpleTwoSided.Bridge.Cert.Up
#check @SimpleTwoSided.Bridge.Cert.Vy
#print axioms SimpleTwoSided.Bridge.Cert.Vy
#check @SimpleTwoSided.Bridge.Cert.Upp
#print axioms SimpleTwoSided.Bridge.Cert.Upp
#check @SimpleTwoSided.Bridge.Cert.Vyy
#print axioms SimpleTwoSided.Bridge.Cert.Vyy
#check @SimpleTwoSided.Bridge.Cert.first
#print axioms SimpleTwoSided.Bridge.Cert.first
#check @SimpleTwoSided.Bridge.Cert.dW
#print axioms SimpleTwoSided.Bridge.Cert.dW
#check @SimpleTwoSided.Bridge.Cert.dFirst
#print axioms SimpleTwoSided.Bridge.Cert.dFirst
#check @SimpleTwoSided.Bridge.Cert.cross
#print axioms SimpleTwoSided.Bridge.Cert.cross
#check @SimpleTwoSided.Bridge.Cert.L
#print axioms SimpleTwoSided.Bridge.Cert.L
#check @SimpleTwoSided.Bridge.Cert.T
#print axioms SimpleTwoSided.Bridge.Cert.T
#check @SimpleTwoSided.Bridge.Cert.mixed
#print axioms SimpleTwoSided.Bridge.Cert.mixed
#check @SimpleTwoSided.Bridge.Cert.identity
#print axioms SimpleTwoSided.Bridge.Cert.identity
#check @SimpleTwoSided.Bridge.dp_u
#print axioms SimpleTwoSided.Bridge.dp_u
#check @SimpleTwoSided.Bridge.dp_v
#print axioms SimpleTwoSided.Bridge.dp_v
#check @SimpleTwoSided.Bridge.dy_u
#print axioms SimpleTwoSided.Bridge.dy_u
#check @SimpleTwoSided.Bridge.dy_v
#print axioms SimpleTwoSided.Bridge.dy_v
#check @SimpleTwoSided.Bridge.dz_u
#print axioms SimpleTwoSided.Bridge.dz_u
#check @SimpleTwoSided.Bridge.dz_v
#print axioms SimpleTwoSided.Bridge.dz_v
#check @SimpleTwoSided.Bridge.dp_nat
#print axioms SimpleTwoSided.Bridge.dp_nat
#check @SimpleTwoSided.Bridge.scaled_pow
#print axioms SimpleTwoSided.Bridge.scaled_pow
#check @SimpleTwoSided.Bridge.scaled_first
#print axioms SimpleTwoSided.Bridge.scaled_first
#check @SimpleTwoSided.Bridge.dW_eq
#print axioms SimpleTwoSided.Bridge.dW_eq
#check @SimpleTwoSided.Bridge.dFirst_eq
#print axioms SimpleTwoSided.Bridge.dFirst_eq
#check @SimpleTwoSided.Bridge.scaled_mixed
#print axioms SimpleTwoSided.Bridge.scaled_mixed
#check @SimpleTwoSided.Bridge.W_ne
#print axioms SimpleTwoSided.Bridge.W_ne
#check @SimpleTwoSided.Bridge.D_eq
#print axioms SimpleTwoSided.Bridge.D_eq
#check @SimpleTwoSided.Bridge.op_scaled
#print axioms SimpleTwoSided.Bridge.op_scaled
#check @SimpleTwoSided.Bridge.op_to_T
#print axioms SimpleTwoSided.Bridge.op_to_T
#check @SimpleTwoSided.Bridge.low1
#print axioms SimpleTwoSided.Bridge.low1
#check @SimpleTwoSided.Bridge.low2
#print axioms SimpleTwoSided.Bridge.low2
#check @SimpleTwoSided.Bridge.restore_one
#print axioms SimpleTwoSided.Bridge.restore_one
#check @SimpleTwoSided.Bridge.restore_two
#print axioms SimpleTwoSided.Bridge.restore_two
#check @SimpleTwoSided.Bridge.lower
#print axioms SimpleTwoSided.Bridge.lower
#check @SimpleTwoSided.Bridge.lower_scaled
#print axioms SimpleTwoSided.Bridge.lower_scaled
#check @SimpleTwoSided.Bridge.pos_lower
#print axioms SimpleTwoSided.Bridge.pos_lower
#check @SimpleTwoSided.Bridge.lead
#print axioms SimpleTwoSided.Bridge.lead
#check @SimpleTwoSided.Bridge.formula
#print axioms SimpleTwoSided.Bridge.formula
#check @SimpleTwoSided.Bridge.pos_lead
#print axioms SimpleTwoSided.Bridge.pos_lead
#check @SimpleTwoSided.Bridge.pos_unscale
#print axioms SimpleTwoSided.Bridge.pos_unscale
#check @SimpleTwoSided.Bridge.linear_main
#print axioms SimpleTwoSided.Bridge.linear_main
#check @SimpleTwoSided.Basis.B
#print axioms SimpleTwoSided.Basis.B
#check @SimpleTwoSided.Basis.ev
#print axioms SimpleTwoSided.Basis.ev
#check @SimpleTwoSided.Basis.ev_s
#print axioms SimpleTwoSided.Basis.ev_s
#check @SimpleTwoSided.Basis.ev_t
#print axioms SimpleTwoSided.Basis.ev_t
#check @SimpleTwoSided.Basis.probe
#print axioms SimpleTwoSided.Basis.probe
#check @SimpleTwoSided.Basis.probe_sum
#print axioms SimpleTwoSided.Basis.probe_sum
#check @SimpleTwoSided.Basis.probe_scale
#print axioms SimpleTwoSided.Basis.probe_scale
#check @SimpleTwoSided.Basis.ev_basis
#print axioms SimpleTwoSided.Basis.ev_basis
#check @SimpleTwoSided.Basis.above
#print axioms SimpleTwoSided.Basis.above
#check @SimpleTwoSided.Basis.pivot
#print axioms SimpleTwoSided.Basis.pivot
#check @SimpleTwoSided.Basis.entry
#print axioms SimpleTwoSided.Basis.entry
#check @SimpleTwoSided.Basis.probe_expansion
#print axioms SimpleTwoSided.Basis.probe_expansion
#check @SimpleTwoSided.Basis.probe_row
#print axioms SimpleTwoSided.Basis.probe_row
#check @SimpleTwoSided.Basis.unique
#print axioms SimpleTwoSided.Basis.unique
#check @SimpleTwoSided.RunWord.seq
#print axioms SimpleTwoSided.RunWord.seq
#check @SimpleTwoSided.RunWord.drops
#print axioms SimpleTwoSided.RunWord.drops
#check @SimpleTwoSided.RunWord.code
#print axioms SimpleTwoSided.RunWord.code
#check @SimpleTwoSided.RunWord.seq_fin
#print axioms SimpleTwoSided.RunWord.seq_fin
#check @SimpleTwoSided.RunWord.seq_lt
#print axioms SimpleTwoSided.RunWord.seq_lt
#check @SimpleTwoSided.RunWord.seq_inv
#print axioms SimpleTwoSided.RunWord.seq_inv
#check @SimpleTwoSided.RunWord.seq_inj
#print axioms SimpleTwoSided.RunWord.seq_inj
#check @SimpleTwoSided.RunWord.drops_step
#print axioms SimpleTwoSided.RunWord.drops_step
#check @SimpleTwoSided.RunWord.drops_mono
#print axioms SimpleTwoSided.RunWord.drops_mono
#check @SimpleTwoSided.RunWord.drops_le
#print axioms SimpleTwoSided.RunWord.drops_le
#check @SimpleTwoSided.RunWord.desc_drops
#print axioms SimpleTwoSided.RunWord.desc_drops
#check @SimpleTwoSided.RunWord.same_run
#print axioms SimpleTwoSided.RunWord.same_run
#check @SimpleTwoSided.RunWord.code_bound
#print axioms SimpleTwoSided.RunWord.code_bound
#check @SimpleTwoSided.RunWord.code_order
#print axioms SimpleTwoSided.RunWord.code_order
#check @SimpleTwoSided.RunWord.inverse_stat
#print axioms SimpleTwoSided.RunWord.inverse_stat
#check @SimpleTwoSided.RunWord.first_ne
#print axioms SimpleTwoSided.RunWord.first_ne
#check @SimpleTwoSided.RunWord.last_ne
#print axioms SimpleTwoSided.RunWord.last_ne
#check @SimpleTwoSided.RunWord.no_pair
#print axioms SimpleTwoSided.RunWord.no_pair
#check @SimpleTwoSided.RunWord.code_first
#print axioms SimpleTwoSided.RunWord.code_first
#check @SimpleTwoSided.RunWord.code_last
#print axioms SimpleTwoSided.RunWord.code_last
#check @SimpleTwoSided.RunWord.code_no_adjacent
#print axioms SimpleTwoSided.RunWord.code_no_adjacent
#check @SimpleTwoSided.RunWord.capacity
#print axioms SimpleTwoSided.RunWord.capacity
#check @SimpleTwoSided.RunWord.support
#print axioms SimpleTwoSided.RunWord.support
#check @SimpleTwoSided.RunWord.decode
#print axioms SimpleTwoSided.RunWord.decode
#check @SimpleTwoSided.RunWord.code_key
#print axioms SimpleTwoSided.RunWord.code_key
#check @SimpleTwoSided.RunWord.decode_code
#print axioms SimpleTwoSided.RunWord.decode_code
#check @SimpleTwoSided.RunWord.code_injective
#print axioms SimpleTwoSided.RunWord.code_injective
#check @SimpleTwoSided.RunWord.code_on_seq
#print axioms SimpleTwoSided.RunWord.code_on_seq
#check @SimpleTwoSided.RunWord.code_outside
#print axioms SimpleTwoSided.RunWord.code_outside
#check @SimpleTwoSided.RunWord.legal
#print axioms SimpleTwoSided.RunWord.legal
#check @SimpleTwoSided.RunWord.legal_code
#print axioms SimpleTwoSided.RunWord.legal_code
#check @SimpleTwoSided.RunWord.legal_exists_unique
#print axioms SimpleTwoSided.RunWord.legal_exists_unique
#check @SimpleTwoSided.RunWord.final_label
#print axioms SimpleTwoSided.RunWord.final_label
#check @SimpleTwoSided.Bridge.probe_monomial
#print axioms SimpleTwoSided.Bridge.probe_monomial
#check @SimpleTwoSided.Bridge.witness
#print axioms SimpleTwoSided.Bridge.witness
#check @SimpleTwoSided.Bridge.support_nat
#print axioms SimpleTwoSided.Bridge.support_nat
#check @SimpleTwoSided.Bridge.simple_of_le_two
#print axioms SimpleTwoSided.Bridge.simple_of_le_two
#check @SimpleTwoSided.Bridge.enumerator_one
#print axioms SimpleTwoSided.Bridge.enumerator_one
#check @SimpleTwoSided.Bridge.enumerator_two
#print axioms SimpleTwoSided.Bridge.enumerator_two
#check @SimpleTwoSided.Bridge.not_simple_three
#print axioms SimpleTwoSided.Bridge.not_simple_three
#check @SimpleTwoSided.Bridge.enumerator_three
#print axioms SimpleTwoSided.Bridge.enumerator_three
#check @SimpleTwoSided.Bridge.small_cases
#print axioms SimpleTwoSided.Bridge.small_cases
#check @SimpleTwoSided.Bridge.lift_basis
#print axioms SimpleTwoSided.Bridge.lift_basis
#check @SimpleTwoSided.Bridge.lift_expansion
#print axioms SimpleTwoSided.Bridge.lift_expansion
#check @SimpleTwoSided.Bridge.lift_injective
#print axioms SimpleTwoSided.Bridge.lift_injective
#check @SimpleTwoSided.Bridge.ratExpansion
#print axioms SimpleTwoSided.Bridge.ratExpansion
#check @SimpleTwoSided.Bridge.cone
#print axioms SimpleTwoSided.Bridge.cone
#check @SimpleTwoSided.Bridge.BQ
#print axioms SimpleTwoSided.Bridge.BQ
#check @SimpleTwoSided.Bridge.evQ
#print axioms SimpleTwoSided.Bridge.evQ
#check @SimpleTwoSided.Bridge.evQ_eq
#print axioms SimpleTwoSided.Bridge.evQ_eq
#check @SimpleTwoSided.Bridge.probeQ
#print axioms SimpleTwoSided.Bridge.probeQ
#check @SimpleTwoSided.Bridge.probeQ_lift
#print axioms SimpleTwoSided.Bridge.probeQ_lift
#check @SimpleTwoSided.Bridge.probeQ_scale
#print axioms SimpleTwoSided.Bridge.probeQ_scale
#check @SimpleTwoSided.Bridge.probeQ_sum
#print axioms SimpleTwoSided.Bridge.probeQ_sum
#check @SimpleTwoSided.Bridge.entryQ
#print axioms SimpleTwoSided.Bridge.entryQ
#check @SimpleTwoSided.Bridge.probeQ_expansion
#print axioms SimpleTwoSided.Bridge.probeQ_expansion
#check @SimpleTwoSided.Bridge.probeQ_row
#print axioms SimpleTwoSided.Bridge.probeQ_row
#check @SimpleTwoSided.Bridge.sum_nat
#print axioms SimpleTwoSided.Bridge.sum_nat
#check @SimpleTwoSided.Bridge.triangular
#print axioms SimpleTwoSided.Bridge.triangular
#check @SimpleTwoSided.Bridge.support
#print axioms SimpleTwoSided.Bridge.support
#check @SimpleTwoSided.Bridge.integral
#print axioms SimpleTwoSided.Bridge.integral
#check @SimpleTwoSided.Bridge.linear_zero
#print axioms SimpleTwoSided.Bridge.linear_zero
#check @SimpleTwoSided.Bridge.linear_sum
#print axioms SimpleTwoSided.Bridge.linear_sum
#check @SimpleTwoSided.Bridge.linear_nat
#print axioms SimpleTwoSided.Bridge.linear_nat
#check @SimpleTwoSided.Bridge.linear_small
#print axioms SimpleTwoSided.Bridge.linear_small
#check @SimpleTwoSided.Formal.coeff_S
#print axioms SimpleTwoSided.Formal.coeff_S
#check @SimpleTwoSided.Formal.split_exists
#print axioms SimpleTwoSided.Formal.split_exists
#check @SimpleTwoSided.Formal.jp
#print axioms SimpleTwoSided.Formal.jp
#check @SimpleTwoSided.Formal.jt
#print axioms SimpleTwoSided.Formal.jt
#check @SimpleTwoSided.Formal.gp_jp
#print axioms SimpleTwoSided.Formal.gp_jp
#check @SimpleTwoSided.Formal.gp_jt
#print axioms SimpleTwoSided.Formal.gp_jt
#check @SimpleTwoSided.Formal.lu
#print axioms SimpleTwoSided.Formal.lu
#check @SimpleTwoSided.Formal.lv
#print axioms SimpleTwoSided.Formal.lv
#check @SimpleTwoSided.Formal.component_match
#print axioms SimpleTwoSided.Formal.component_match
#check @SimpleTwoSided.Formal.starts_S
#print axioms SimpleTwoSided.Formal.starts_S
#check @SimpleTwoSided.Formal.starts_Z
#print axioms SimpleTwoSided.Formal.starts_Z
#check @SimpleTwoSided.Formal.starts_L
#print axioms SimpleTwoSided.Formal.starts_L
#check @SimpleTwoSided.Formal.starts_lu
#print axioms SimpleTwoSided.Formal.starts_lu
#check @SimpleTwoSided.Formal.approx_mix
#print axioms SimpleTwoSided.Formal.approx_mix
#check @SimpleTwoSided.Formal.approx_square
#print axioms SimpleTwoSided.Formal.approx_square
#check @SimpleTwoSided.Formal.loss
#print axioms SimpleTwoSided.Formal.loss
#check @SimpleTwoSided.Formal.k1
#print axioms SimpleTwoSided.Formal.k1
#check @SimpleTwoSided.Formal.k2
#print axioms SimpleTwoSided.Formal.k2
#check @SimpleTwoSided.Formal.rem1
#print axioms SimpleTwoSided.Formal.rem1
#check @SimpleTwoSided.Formal.rem2
#print axioms SimpleTwoSided.Formal.rem2
#check @SimpleTwoSided.Formal.Y
#print axioms SimpleTwoSided.Formal.Y
#check @SimpleTwoSided.Formal.pay
#print axioms SimpleTwoSided.Formal.pay
#check @SimpleTwoSided.Formal.sq
#print axioms SimpleTwoSided.Formal.sq
#check @SimpleTwoSided.Formal.U
#print axioms SimpleTwoSided.Formal.U
#check @SimpleTwoSided.Formal.den_loss
#print axioms SimpleTwoSided.Formal.den_loss
#check @SimpleTwoSided.Formal.mix_pay
#print axioms SimpleTwoSided.Formal.mix_pay
#check @SimpleTwoSided.Formal.square_pay
#print axioms SimpleTwoSided.Formal.square_pay
#check @SimpleTwoSided.Formal.rhs
#print axioms SimpleTwoSided.Formal.rhs
#check @SimpleTwoSided.Formal.approx_rhs
#print axioms SimpleTwoSided.Formal.approx_rhs
#check @SimpleTwoSided.Formal.loss_start
#print axioms SimpleTwoSided.Formal.loss_start
#check @SimpleTwoSided.Formal.rhs_cut
#print axioms SimpleTwoSided.Formal.rhs_cut
#check @SimpleTwoSided.Formal.gp_A
#print axioms SimpleTwoSided.Formal.gp_A
#check @SimpleTwoSided.Formal.gp_loss
#print axioms SimpleTwoSided.Formal.gp_loss
#check @SimpleTwoSided.Formal.gp_base0
#print axioms SimpleTwoSided.Formal.gp_base0
#check @SimpleTwoSided.Formal.gp_base1
#print axioms SimpleTwoSided.Formal.gp_base1
#check @SimpleTwoSided.Formal.gp_k1
#print axioms SimpleTwoSided.Formal.gp_k1
#check @SimpleTwoSided.Formal.gp_k2
#print axioms SimpleTwoSided.Formal.gp_k2
#check @SimpleTwoSided.Formal.gp_tail
#print axioms SimpleTwoSided.Formal.gp_tail
#check @SimpleTwoSided.Formal.gp_rem1
#print axioms SimpleTwoSided.Formal.gp_rem1
#check @SimpleTwoSided.Formal.gp_rem2
#print axioms SimpleTwoSided.Formal.gp_rem2
#check @SimpleTwoSided.Formal.gp_Y
#print axioms SimpleTwoSided.Formal.gp_Y
#check @SimpleTwoSided.Formal.gp_pay
#print axioms SimpleTwoSided.Formal.gp_pay
#check @SimpleTwoSided.Formal.gp_sq
#print axioms SimpleTwoSided.Formal.gp_sq
#check @SimpleTwoSided.Formal.gp_rhs
#print axioms SimpleTwoSided.Formal.gp_rhs
#check @SimpleTwoSided.Formal.all_coeff
#print axioms SimpleTwoSided.Formal.all_coeff
#check @SimpleTwoSided.Formal.positive
#print axioms SimpleTwoSided.Formal.positive
#check @SimpleTwoSided.simple_two_sided
#print axioms SimpleTwoSided.simple_two_sided
#check @SimpleTwoSided.G21F.Tri
#print axioms SimpleTwoSided.G21F.Tri
#check @SimpleTwoSided.G21F.G
#print axioms SimpleTwoSided.G21F.G
#check @SimpleTwoSided.G21F.part
#print axioms SimpleTwoSided.G21F.part
#check @SimpleTwoSided.G21F.gp
#print axioms SimpleTwoSided.G21F.gp
#check @SimpleTwoSided.G21F.gt
#print axioms SimpleTwoSided.G21F.gt
#check @SimpleTwoSided.G21F.ev
#print axioms SimpleTwoSided.G21F.ev
#check @SimpleTwoSided.G21F.var3
#print axioms SimpleTwoSided.G21F.var3
#check @SimpleTwoSided.G21F.trunc
#print axioms SimpleTwoSided.G21F.trunc
#check @SimpleTwoSided.G21F.row
#print axioms SimpleTwoSided.G21F.row
#check @SimpleTwoSided.G21F.gamma_row
#print axioms SimpleTwoSided.G21F.gamma_row
#check @SimpleTwoSided.G21F.coeff_part
#print axioms SimpleTwoSided.G21F.coeff_part
#check @SimpleTwoSided.G21F.coeff_ev
#print axioms SimpleTwoSided.G21F.coeff_ev
#check @SimpleTwoSided.G21F.ev_G
#print axioms SimpleTwoSided.G21F.ev_G
#check @SimpleTwoSided.G21F.ev_dx
#print axioms SimpleTwoSided.G21F.ev_dx
#check @SimpleTwoSided.G21F.ev_Gx
#print axioms SimpleTwoSided.G21F.ev_Gx
#check @SimpleTwoSided.G21F.ev_trunc
#print axioms SimpleTwoSided.G21F.ev_trunc
#check @SimpleTwoSided.G21F.part_trunc
#print axioms SimpleTwoSided.G21F.part_trunc
#check @SimpleTwoSided.G21F.gt_trunc
#print axioms SimpleTwoSided.G21F.gt_trunc
#check @SimpleTwoSided.G21F.poly_chain
#print axioms SimpleTwoSided.G21F.poly_chain
#check @SimpleTwoSided.G21F.series_chain
#print axioms SimpleTwoSided.G21F.series_chain
#check @SimpleTwoSided.G21F.chain_s
#print axioms SimpleTwoSided.G21F.chain_s
#check @SimpleTwoSided.G21F.chain_t
#print axioms SimpleTwoSided.G21F.chain_t
#check @SimpleTwoSided.G21F.euler_row
#print axioms SimpleTwoSided.G21F.euler_row
#check @SimpleTwoSided.G21F.euler
#print axioms SimpleTwoSided.G21F.euler
#check @SimpleTwoSided.G21F.euler_ev
#print axioms SimpleTwoSided.G21F.euler_ev
#check @SimpleTwoSided.G21F.signed_jets
#print axioms SimpleTwoSided.G21F.signed_jets
#check @SimpleTwoSided.G21F.jet_unique
#print axioms SimpleTwoSided.G21F.jet_unique
#check @SimpleTwoSided.G21F.jets_trunc
#print axioms SimpleTwoSided.G21F.jets_trunc
#check @SimpleTwoSided.G21F.match_trunc
#print axioms SimpleTwoSided.G21F.match_trunc
#check @SimpleTwoSided.G21F.match_x_trunc
#print axioms SimpleTwoSided.G21F.match_x_trunc
#check @SimpleTwoSided.G21F.match_row
#print axioms SimpleTwoSided.G21F.match_row
#check @SimpleTwoSided.G21F.match_full
#print axioms SimpleTwoSided.G21F.match_full
#check @SimpleTwoSided.G21F.before_substitution
#print axioms SimpleTwoSided.G21F.before_substitution
#check @SimpleTwoSided.G21F.wz
#print axioms SimpleTwoSided.G21F.wz
#check @SimpleTwoSided.G21F.Grade
#print axioms SimpleTwoSided.G21F.Grade
#check @SimpleTwoSided.G21F.cast_weight
#print axioms SimpleTwoSided.G21F.cast_weight
#check @SimpleTwoSided.G21F.Grade.support
#print axioms SimpleTwoSided.G21F.Grade.support
#check @SimpleTwoSided.G21F.Grade.natural
#print axioms SimpleTwoSided.G21F.Grade.natural
#check @SimpleTwoSided.G21F.Grade.add
#print axioms SimpleTwoSided.G21F.Grade.add
#check @SimpleTwoSided.G21F.Grade.sub
#print axioms SimpleTwoSided.G21F.Grade.sub
#check @SimpleTwoSided.G21F.Grade.mul
#print axioms SimpleTwoSided.G21F.Grade.mul
#check @SimpleTwoSided.G21F.Grade.const
#print axioms SimpleTwoSided.G21F.Grade.const
#check @SimpleTwoSided.G21F.Grade.x
#print axioms SimpleTwoSided.G21F.Grade.x
#check @SimpleTwoSided.G21F.Grade.one
#print axioms SimpleTwoSided.G21F.Grade.one
#check @SimpleTwoSided.G21F.Grade.two
#print axioms SimpleTwoSided.G21F.Grade.two
#check @SimpleTwoSided.G21F.Grade.four
#print axioms SimpleTwoSided.G21F.Grade.four
#check @SimpleTwoSided.G21F.Grade.pow
#print axioms SimpleTwoSided.G21F.Grade.pow
#check @SimpleTwoSided.G21F.Grade.deriv
#print axioms SimpleTwoSided.G21F.Grade.deriv
#check @SimpleTwoSided.G21F.Grade.deriv_var
#print axioms SimpleTwoSided.G21F.Grade.deriv_var
#check @SimpleTwoSided.G21F.Grade.p
#print axioms SimpleTwoSided.G21F.Grade.p
#check @SimpleTwoSided.G21F.Grade.t
#print axioms SimpleTwoSided.G21F.Grade.t
#check @SimpleTwoSided.G21F.Grade.cut
#print axioms SimpleTwoSided.G21F.Grade.cut
#check @SimpleTwoSided.G21F.Grade.inv
#print axioms SimpleTwoSided.G21F.Grade.inv
#check @SimpleTwoSided.G21F.grade_G
#print axioms SimpleTwoSided.G21F.grade_G
#check @SimpleTwoSided.G21F.grade_p
#print axioms SimpleTwoSided.G21F.grade_p
#check @SimpleTwoSided.G21F.grade_y
#print axioms SimpleTwoSided.G21F.grade_y
#check @SimpleTwoSided.G21F.grade_z
#print axioms SimpleTwoSided.G21F.grade_z
#check @SimpleTwoSided.G21F.aa
#print axioms SimpleTwoSided.G21F.aa
#check @SimpleTwoSided.G21F.cc
#print axioms SimpleTwoSided.G21F.cc
#check @SimpleTwoSided.G21F.kk₁
#print axioms SimpleTwoSided.G21F.kk₁
#check @SimpleTwoSided.G21F.kk₂
#print axioms SimpleTwoSided.G21F.kk₂
#check @SimpleTwoSided.G21F.qq
#print axioms SimpleTwoSided.G21F.qq
#check @SimpleTwoSided.G21F.nn
#print axioms SimpleTwoSided.G21F.nn
#check @SimpleTwoSided.G21F.dd
#print axioms SimpleTwoSided.G21F.dd
#check @SimpleTwoSided.G21F.rr
#print axioms SimpleTwoSided.G21F.rr
#check @SimpleTwoSided.G21F.term
#print axioms SimpleTwoSided.G21F.term
#check @SimpleTwoSided.G21F.quot3
#print axioms SimpleTwoSided.G21F.quot3
#check @SimpleTwoSided.G21F.grade_aa
#print axioms SimpleTwoSided.G21F.grade_aa
#check @SimpleTwoSided.G21F.grade_cc
#print axioms SimpleTwoSided.G21F.grade_cc
#check @SimpleTwoSided.G21F.grade_kk₁
#print axioms SimpleTwoSided.G21F.grade_kk₁
#check @SimpleTwoSided.G21F.grade_kk₂
#print axioms SimpleTwoSided.G21F.grade_kk₂
#check @SimpleTwoSided.G21F.grade_qq
#print axioms SimpleTwoSided.G21F.grade_qq
#check @SimpleTwoSided.G21F.grade_nn
#print axioms SimpleTwoSided.G21F.grade_nn
#check @SimpleTwoSided.G21F.grade_rr
#print axioms SimpleTwoSided.G21F.grade_rr
#check @SimpleTwoSided.G21F.grade_term
#print axioms SimpleTwoSided.G21F.grade_term
#check @SimpleTwoSided.G21F.grade_dd
#print axioms SimpleTwoSided.G21F.grade_dd
#check @SimpleTwoSided.G21F.grade_quot
#print axioms SimpleTwoSided.G21F.grade_quot
#check @SimpleTwoSided.G21F.table
#print axioms SimpleTwoSided.G21F.table
#check @SimpleTwoSided.G21F.ep
#print axioms SimpleTwoSided.G21F.ep
#check @SimpleTwoSided.G21F.ey
#print axioms SimpleTwoSided.G21F.ey
#check @SimpleTwoSided.G21F.ez
#print axioms SimpleTwoSided.G21F.ez
#check @SimpleTwoSided.G21F.ex
#print axioms SimpleTwoSided.G21F.ex
#check @SimpleTwoSided.G21F.ev_aa
#print axioms SimpleTwoSided.G21F.ev_aa
#check @SimpleTwoSided.G21F.ev_cc
#print axioms SimpleTwoSided.G21F.ev_cc
#check @SimpleTwoSided.G21F.ev_kk₁
#print axioms SimpleTwoSided.G21F.ev_kk₁
#check @SimpleTwoSided.G21F.ev_kk₂
#print axioms SimpleTwoSided.G21F.ev_kk₂
#check @SimpleTwoSided.G21F.ev_qq
#print axioms SimpleTwoSided.G21F.ev_qq
#check @SimpleTwoSided.G21F.ev_sq
#print axioms SimpleTwoSided.G21F.ev_sq
#check @SimpleTwoSided.G21F.Fits
#print axioms SimpleTwoSided.G21F.Fits
#check @SimpleTwoSided.G21F.fits_G
#print axioms SimpleTwoSided.G21F.fits_G
#check @SimpleTwoSided.G21F.fits_trunc
#print axioms SimpleTwoSided.G21F.fits_trunc
#check @SimpleTwoSided.G21F.cc_unit
#print axioms SimpleTwoSided.G21F.cc_unit
#check @SimpleTwoSided.G21F.ev_inv
#print axioms SimpleTwoSided.G21F.ev_inv
#check @SimpleTwoSided.G21F.ev_invC
#print axioms SimpleTwoSided.G21F.ev_invC
#check @SimpleTwoSided.G21F.ev_dd
#print axioms SimpleTwoSided.G21F.ev_dd
#check @SimpleTwoSided.G21F.ev_rr
#print axioms SimpleTwoSided.G21F.ev_rr
#check @SimpleTwoSided.G21F.Fits.dd_zero
#print axioms SimpleTwoSided.G21F.Fits.dd_zero
#check @SimpleTwoSided.G21F.Fits.dd_unit
#print axioms SimpleTwoSided.G21F.Fits.dd_unit
#check @SimpleTwoSided.G21F.Fits.ev_nn
#print axioms SimpleTwoSided.G21F.Fits.ev_nn
#check @SimpleTwoSided.G21F.Fits.ev_term
#print axioms SimpleTwoSided.G21F.Fits.ev_term
#check @SimpleTwoSided.G21F.Fits.ev_quot
#print axioms SimpleTwoSided.G21F.Fits.ev_quot
#check @SimpleTwoSided.G21F.independent_master
#print axioms SimpleTwoSided.G21F.independent_master
#check @SimpleTwoSided.G21F.independent_cut
#print axioms SimpleTwoSided.G21F.independent_cut
#check @SimpleTwoSided.G21F.Grade.at_row
#print axioms SimpleTwoSided.G21F.Grade.at_row
#check @SimpleTwoSided.G21F.Grade.minus_one
#print axioms SimpleTwoSided.G21F.Grade.minus_one
#check @SimpleTwoSided.G21F.Fits.starts
#print axioms SimpleTwoSided.G21F.Fits.starts
#check @SimpleTwoSided.G21F.Fits.order
#print axioms SimpleTwoSided.G21F.Fits.order
#check @SimpleTwoSided.G21F.Fits.geom
#print axioms SimpleTwoSided.G21F.Fits.geom
#check @SimpleTwoSided.G21F.term_unchanged
#print axioms SimpleTwoSided.G21F.term_unchanged
#check @SimpleTwoSided.G21F.quotient_unchanged
#print axioms SimpleTwoSided.G21F.quotient_unchanged
#check @SimpleTwoSided.G21F.Nonneg3
#print axioms SimpleTwoSided.G21F.Nonneg3
#check @SimpleTwoSided.G21F.nonneg_of_pos
#print axioms SimpleTwoSided.G21F.nonneg_of_pos
#check @SimpleTwoSided.G21F.Grade.lift_nonneg
#print axioms SimpleTwoSided.G21F.Grade.lift_nonneg
#check @SimpleTwoSided.G21F.truncated_positive
#print axioms SimpleTwoSided.G21F.truncated_positive
#check @SimpleTwoSided.G21F.term_nonneg
#print axioms SimpleTwoSided.G21F.term_nonneg
#check @SimpleTwoSided.G21F.quotient_nonneg
#print axioms SimpleTwoSided.G21F.quotient_nonneg
#check @SimpleTwoSided.G21F.RowOK
#print axioms SimpleTwoSided.G21F.RowOK
#check @SimpleTwoSided.G21F.signed_to_pos
#print axioms SimpleTwoSided.G21F.signed_to_pos
#check @SimpleTwoSided.G21F.linear_lift
#print axioms SimpleTwoSided.G21F.linear_lift
#check @SimpleTwoSided.G21F.row_identity
#print axioms SimpleTwoSided.G21F.row_identity
#check @SimpleTwoSided.G21F.row_positive
#print axioms SimpleTwoSided.G21F.row_positive
#check @SimpleTwoSided.G21F.signed_induction
#print axioms SimpleTwoSided.G21F.signed_induction
#check @SimpleTwoSided.G21F.actual_expansion
#print axioms SimpleTwoSided.G21F.actual_expansion
#check @SimpleTwoSided.G21F.claim_from_rows
#print axioms SimpleTwoSided.G21F.claim_from_rows
#check @SimpleTwoSided.G21.lower
#print axioms SimpleTwoSided.G21.lower
#check @SimpleTwoSided.G21.row
#print axioms SimpleTwoSided.G21.row
#check @SimpleTwoSided.G21.lower_congr
#print axioms SimpleTwoSided.G21.lower_congr
#check @SimpleTwoSided.G21.probes_unique
#print axioms SimpleTwoSided.G21.probes_unique
#check @SimpleTwoSided.G21.rat_unique
#print axioms SimpleTwoSided.G21.rat_unique
#check @SimpleTwoSided.G21.castZ
#print axioms SimpleTwoSided.G21.castZ
#check @SimpleTwoSided.G21.int_unique
#print axioms SimpleTwoSided.G21.int_unique
#check @SimpleTwoSided.G21.solve
#print axioms SimpleTwoSided.G21.solve
#check @SimpleTwoSided.G21.solve_eq
#print axioms SimpleTwoSided.G21.solve_eq
#check @SimpleTwoSided.G21.lowerZ
#print axioms SimpleTwoSided.G21.lowerZ
#check @SimpleTwoSided.G21.cast_lowerZ
#print axioms SimpleTwoSided.G21.cast_lowerZ
#check @SimpleTwoSided.G21.eliminateQ
#print axioms SimpleTwoSided.G21.eliminateQ
#check @SimpleTwoSided.G21.eliminateZ
#print axioms SimpleTwoSided.G21.eliminateZ
#check @SimpleTwoSided.Examples.productStarts
#print axioms SimpleTwoSided.Examples.productStarts
#check @SimpleTwoSided.Examples.addStarts
#print axioms SimpleTwoSided.Examples.addStarts
#check @SimpleTwoSided.Examples.strip
#print axioms SimpleTwoSided.Examples.strip
#check @SimpleTwoSided.Examples.leading
#print axioms SimpleTwoSided.Examples.leading
#check @SimpleTwoSided.Examples.gapL
#print axioms SimpleTwoSided.Examples.gapL
#check @SimpleTwoSided.Examples.cross
#print axioms SimpleTwoSided.Examples.cross
#check @SimpleTwoSided.Examples.gapCross
#print axioms SimpleTwoSided.Examples.gapCross
#check @SimpleTwoSided.Examples.invDen
#print axioms SimpleTwoSided.Examples.invDen
#check @SimpleTwoSided.Examples.purePart
#print axioms SimpleTwoSided.Examples.purePart
#check @SimpleTwoSided.Examples.mixedPart
#print axioms SimpleTwoSided.Examples.mixedPart
#check @SimpleTwoSided.Examples.feedback
#print axioms SimpleTwoSided.Examples.feedback
#check @SimpleTwoSided.Examples.diffPart
#print axioms SimpleTwoSided.Examples.diffPart
#check @SimpleTwoSided.Examples.squarePart
#print axioms SimpleTwoSided.Examples.squarePart
#check @SimpleTwoSided.Examples.gapFeedback
#print axioms SimpleTwoSided.Examples.gapFeedback
#check @SimpleTwoSided.Examples.gapDiff
#print axioms SimpleTwoSided.Examples.gapDiff
#check @SimpleTwoSided.Examples.gapSquare
#print axioms SimpleTwoSided.Examples.gapSquare
#check @SimpleTwoSided.Examples.gapMixed
#print axioms SimpleTwoSided.Examples.gapMixed
#check @SimpleTwoSided.Examples.inverse
#print axioms SimpleTwoSided.Examples.inverse
#check @SimpleTwoSided.Examples.splitZ
#print axioms SimpleTwoSided.Examples.splitZ
#check @SimpleTwoSided.Examples.lowZ
#print axioms SimpleTwoSided.Examples.lowZ
#check @SimpleTwoSided.Examples.invStep
#print axioms SimpleTwoSided.Examples.invStep
#check @SimpleTwoSided.Examples.unitInv
#print axioms SimpleTwoSided.Examples.unitInv
#check @SimpleTwoSided.Examples.invRow
#print axioms SimpleTwoSided.Examples.invRow
#check @SimpleTwoSided.Examples.inv1
#print axioms SimpleTwoSided.Examples.inv1
#check @SimpleTwoSided.Examples.inv2
#print axioms SimpleTwoSided.Examples.inv2
#check @SimpleTwoSided.Examples.pureShape
#print axioms SimpleTwoSided.Examples.pureShape
#check @SimpleTwoSided.Examples.pureRow
#print axioms SimpleTwoSided.Examples.pureRow
#check @SimpleTwoSided.Examples.pure4
#print axioms SimpleTwoSided.Examples.pure4
#check @SimpleTwoSided.Examples.pure5
#print axioms SimpleTwoSided.Examples.pure5
#check @SimpleTwoSided.Examples.pure6
#print axioms SimpleTwoSided.Examples.pure6
#check @SimpleTwoSided.Examples.step
#print axioms SimpleTwoSided.Examples.step
#check @SimpleTwoSided.Examples.s4
#print axioms SimpleTwoSided.Examples.s4
#check @SimpleTwoSided.Examples.scaled4
#print axioms SimpleTwoSided.Examples.scaled4
#check @SimpleTwoSided.Examples.lin5
#print axioms SimpleTwoSided.Examples.lin5
#check @SimpleTwoSided.Examples.lin4
#print axioms SimpleTwoSided.Examples.lin4
#check @SimpleTwoSided.Examples.s5
#print axioms SimpleTwoSided.Examples.s5
#check @SimpleTwoSided.Examples.left4
#print axioms SimpleTwoSided.Examples.left4
#check @SimpleTwoSided.Examples.right4
#print axioms SimpleTwoSided.Examples.right4
#check @SimpleTwoSided.Examples.cross4
#print axioms SimpleTwoSided.Examples.cross4
#check @SimpleTwoSided.Examples.mixed6
#print axioms SimpleTwoSided.Examples.mixed6
#check @SimpleTwoSided.Examples.table6
#print axioms SimpleTwoSided.Examples.table6
#check @SimpleTwoSided.Examples.s6
#print axioms SimpleTwoSided.Examples.s6
#check @SimpleTwoSided.Examples.fromCoeff
#print axioms SimpleTwoSided.Examples.fromCoeff
#check @SimpleTwoSided.Examples.enumerator_four
#print axioms SimpleTwoSided.Examples.enumerator_four
#check @SimpleTwoSided.Examples.enumerator_five
#print axioms SimpleTwoSided.Examples.enumerator_five
#check @SimpleTwoSided.Examples.enumerator_six
#print axioms SimpleTwoSided.Examples.enumerator_six
#check @SimpleTwoSided.Examples.at23
#print axioms SimpleTwoSided.Examples.at23
#check @SimpleTwoSided.Examples.value_four
#print axioms SimpleTwoSided.Examples.value_four
#check @SimpleTwoSided.Examples.values_six
#print axioms SimpleTwoSided.Examples.values_six
#check @SimpleTwoSided.Examples.value_six
#print axioms SimpleTwoSided.Examples.value_six
#check @SimpleTwoSided.Formal.G21L3.invC
#print axioms SimpleTwoSided.Formal.G21L3.invC
#check @SimpleTwoSided.Formal.G21L3.num
#print axioms SimpleTwoSided.Formal.G21L3.num
#check @SimpleTwoSided.Formal.G21L3.first
#print axioms SimpleTwoSided.Formal.G21L3.first
#check @SimpleTwoSided.Formal.G21L3.ratio
#print axioms SimpleTwoSided.Formal.G21L3.ratio
#check @SimpleTwoSided.Formal.G21L3.summand
#print axioms SimpleTwoSided.Formal.G21L3.summand
#check @SimpleTwoSided.Formal.G21L3.den_invC
#print axioms SimpleTwoSided.Formal.G21L3.den_invC
#check @SimpleTwoSided.Formal.G21L3.balance
#print axioms SimpleTwoSided.Formal.G21L3.balance
#check @SimpleTwoSided.Formal.G21L3.starts_mul
#print axioms SimpleTwoSided.Formal.G21L3.starts_mul
#check @SimpleTwoSided.Formal.G21L3.starts_pow
#print axioms SimpleTwoSided.Formal.G21L3.starts_pow
#check @SimpleTwoSided.Formal.G21L3.finite_coeff
#print axioms SimpleTwoSided.Formal.G21L3.finite_coeff
#check @SimpleTwoSided.Formal.G21L3.agree_of_eq
#print axioms SimpleTwoSided.Formal.G21L3.agree_of_eq
#check @SimpleTwoSided.Formal.G21L3.invC_coeff
#print axioms SimpleTwoSided.Formal.G21L3.invC_coeff
#check @SimpleTwoSided.Formal.G21L3.gp_invC
#print axioms SimpleTwoSided.Formal.G21L3.gp_invC
#check @SimpleTwoSided.Formal.G21L3.ratio_start
#print axioms SimpleTwoSided.Formal.G21L3.ratio_start
#check @SimpleTwoSided.Formal.G21L3.starts_add
#print axioms SimpleTwoSided.Formal.G21L3.starts_add
#check @SimpleTwoSided.Formal.G21L3.L_start
#print axioms SimpleTwoSided.Formal.G21L3.L_start
#check @SimpleTwoSided.Formal.G21L3.mix_start
#print axioms SimpleTwoSided.Formal.G21L3.mix_start
#check @SimpleTwoSided.Formal.G21L3.source_orders
#print axioms SimpleTwoSided.Formal.G21L3.source_orders
#check @SimpleTwoSided.Formal.G21L3.num_start
#print axioms SimpleTwoSided.Formal.G21L3.num_start
#check @SimpleTwoSided.Formal.G21L3.term_start
#print axioms SimpleTwoSided.Formal.G21L3.term_start
#check @SimpleTwoSided.Formal.G21L3.L_agree
#print axioms SimpleTwoSided.Formal.G21L3.L_agree
#check @SimpleTwoSided.Formal.G21L3.mix_agree
#print axioms SimpleTwoSided.Formal.G21L3.mix_agree
#check @SimpleTwoSided.Formal.G21L3.square_agree
#print axioms SimpleTwoSided.Formal.G21L3.square_agree
#check @SimpleTwoSided.Formal.G21L3.derivative_agree
#print axioms SimpleTwoSided.Formal.G21L3.derivative_agree
#check @SimpleTwoSided.Formal.G21L3.first_agree
#print axioms SimpleTwoSided.Formal.G21L3.first_agree
#check @SimpleTwoSided.Formal.G21L3.ratio_agree
#print axioms SimpleTwoSided.Formal.G21L3.ratio_agree
#check @SimpleTwoSided.Formal.G21L3.ratio_pow_agree
#print axioms SimpleTwoSided.Formal.G21L3.ratio_pow_agree
#check @SimpleTwoSided.Formal.G21L3.denominator_cut
#print axioms SimpleTwoSided.Formal.G21L3.denominator_cut
#check @SimpleTwoSided.Formal.G21L3.term_cut
#print axioms SimpleTwoSided.Formal.G21L3.term_cut
#check @SimpleTwoSided.Formal.G21L3.count
#print axioms SimpleTwoSided.Formal.G21L3.count
#check @SimpleTwoSided.Formal.G21L3.mem_count
#print axioms SimpleTwoSided.Formal.G21L3.mem_count
#check @SimpleTwoSided.Formal.G21L3.divisor
#print axioms SimpleTwoSided.Formal.G21L3.divisor
#check @SimpleTwoSided.Formal.G21L3.quotient
#print axioms SimpleTwoSided.Formal.G21L3.quotient
#check @SimpleTwoSided.Formal.G21L3.divisor_unit
#print axioms SimpleTwoSided.Formal.G21L3.divisor_unit
#check @SimpleTwoSided.Formal.G21L3.Z_quotient
#print axioms SimpleTwoSided.Formal.G21L3.Z_quotient
#check @SimpleTwoSided.Formal.G21L3.quotient_balance
#print axioms SimpleTwoSided.Formal.G21L3.quotient_balance
#check @SimpleTwoSided.Formal.G21L3.quotient_geom
#print axioms SimpleTwoSided.Formal.G21L3.quotient_geom
#check @SimpleTwoSided.Formal.G21L3.quotient_cut
#print axioms SimpleTwoSided.Formal.G21L3.quotient_cut
#check @SimpleTwoSided.Formal.G21L3.coeff_Z
#print axioms SimpleTwoSided.Formal.G21L3.coeff_Z
#check @SimpleTwoSided.Formal.G21L3.coeff_Z_cut
#print axioms SimpleTwoSided.Formal.G21L3.coeff_Z_cut
#check @SimpleTwoSided.Formal.G21L3.jet
#print axioms SimpleTwoSided.Formal.G21L3.jet
#check @SimpleTwoSided.Formal.G21L3.jet_cut
#print axioms SimpleTwoSided.Formal.G21L3.jet_cut
#check @SimpleTwoSided.Formal.G21L3.cut_L
#print axioms SimpleTwoSided.Formal.G21L3.cut_L
#check @SimpleTwoSided.Formal.G21L3.cut_agree
#print axioms SimpleTwoSided.Formal.G21L3.cut_agree
#check @SimpleTwoSided.Formal.G21L3.Earlier
#print axioms SimpleTwoSided.Formal.G21L3.Earlier
#check @SimpleTwoSided.Formal.G21L3.jet_match
#print axioms SimpleTwoSided.Formal.G21L3.jet_match
#check @SimpleTwoSided.Formal.G21L3.K₁
#print axioms SimpleTwoSided.Formal.G21L3.K₁
#check @SimpleTwoSided.Formal.G21L3.K₂
#print axioms SimpleTwoSided.Formal.G21L3.K₂
#check @SimpleTwoSided.Formal.G21L3.quad
#print axioms SimpleTwoSided.Formal.G21L3.quad
#check @SimpleTwoSided.Formal.G21L3.mix_jet
#print axioms SimpleTwoSided.Formal.G21L3.mix_jet
#check @SimpleTwoSided.Formal.G21L3.quad_jet
#print axioms SimpleTwoSided.Formal.G21L3.quad_jet
#check @SimpleTwoSided.Formal.G21L3.absorb₁
#print axioms SimpleTwoSided.Formal.G21L3.absorb₁
#check @SimpleTwoSided.Formal.G21L3.absorb₂
#print axioms SimpleTwoSided.Formal.G21L3.absorb₂
#check @SimpleTwoSided.Formal.G21L3.gp_K₁_div
#print axioms SimpleTwoSided.Formal.G21L3.gp_K₁_div
#check @SimpleTwoSided.Formal.G21L3.gp_K₂_div
#print axioms SimpleTwoSided.Formal.G21L3.gp_K₂_div
#check @SimpleTwoSided.Formal.G21L3.gp_quad
#print axioms SimpleTwoSided.Formal.G21L3.gp_quad
#check @SimpleTwoSided.Formal.G21L3.gp_cut_S
#print axioms SimpleTwoSided.Formal.G21L3.gp_cut_S
#check @SimpleTwoSided.Formal.G21L3.gp_ratio_cut
#print axioms SimpleTwoSided.Formal.G21L3.gp_ratio_cut
#check @SimpleTwoSided.Formal.G21L3.gp_mix_div
#print axioms SimpleTwoSided.Formal.G21L3.gp_mix_div
#check @SimpleTwoSided.Formal.G21L3.gp_first_cut
#print axioms SimpleTwoSided.Formal.G21L3.gp_first_cut
#check @SimpleTwoSided.Formal.G21L3.gp_term_cut
#print axioms SimpleTwoSided.Formal.G21L3.gp_term_cut
#check @SimpleTwoSided.Formal.G21L3.weight_Z
#print axioms SimpleTwoSided.Formal.G21L3.weight_Z
#check @SimpleTwoSided.Formal.G21L3.rhs_cut_eq_sum
#print axioms SimpleTwoSided.Formal.G21L3.rhs_cut_eq_sum
#check @SimpleTwoSided.Formal.G21L3.coeff_S_cut
#print axioms SimpleTwoSided.Formal.G21L3.coeff_S_cut
#check @SimpleTwoSided.Formal.G21L3.weight_step
#print axioms SimpleTwoSided.Formal.G21L3.weight_step
#check @SimpleTwoSided.Formal.G21L3.small_pos
#print axioms SimpleTwoSided.Formal.G21L3.small_pos
#check @SimpleTwoSided.Formal.G21L3.claim_via_geom
#print axioms SimpleTwoSided.Formal.G21L3.claim_via_geom
#check @SimpleTwoSided.Formal.G21L3.gp_quotient_cut
#print axioms SimpleTwoSided.Formal.G21L3.gp_quotient_cut
#check @SimpleTwoSided.Formal.G21L3.gp_summand
#print axioms SimpleTwoSided.Formal.G21L3.gp_summand
#check @SimpleTwoSided.Formal.G21L3.gp_quotient
#print axioms SimpleTwoSided.Formal.G21L3.gp_quotient
#check @SimpleTwoSided.Formal.G21L3.master
#print axioms SimpleTwoSided.Formal.G21L3.master
#check @SimpleTwoSided.Formal.G21L3.linear_cut
#print axioms SimpleTwoSided.Formal.G21L3.linear_cut
#check @SimpleTwoSided.Formal.G21L3.master_cut
#print axioms SimpleTwoSided.Formal.G21L3.master_cut
#check @SimpleTwoSided.Formal.G21L3.term_expansion
#print axioms SimpleTwoSided.Formal.G21L3.term_expansion
#check @SimpleTwoSided.Formal.G21L3.Signed
#print axioms SimpleTwoSided.Formal.G21L3.Signed
#check @SimpleTwoSided.Formal.G21L3.signed_den
#print axioms SimpleTwoSided.Formal.G21L3.signed_den
#check @SimpleTwoSided.Formal.G21L3.signed_of_div
#print axioms SimpleTwoSided.Formal.G21L3.signed_of_div
#check @SimpleTwoSided.Formal.G21L3.signed_K₁
#print axioms SimpleTwoSided.Formal.G21L3.signed_K₁
#check @SimpleTwoSided.Formal.G21L3.signed_K₂
#print axioms SimpleTwoSided.Formal.G21L3.signed_K₂
#check @SimpleTwoSided.Formal.G21L3.signed_num_cut
#print axioms SimpleTwoSided.Formal.G21L3.signed_num_cut
#check @SimpleTwoSided.Formal.G21L3.signed_num
#print axioms SimpleTwoSided.Formal.G21L3.signed_num
#check @SimpleTwoSided.Formal.G21L3.det_ne
#print axioms SimpleTwoSided.Formal.G21L3.det_ne
#check @SimpleTwoSided.Formal.G21L3.split_zero
#print axioms SimpleTwoSided.Formal.G21L3.split_zero
#check @SimpleTwoSided.Formal.G21L3.components_start
#print axioms SimpleTwoSided.Formal.G21L3.components_start
#check @SimpleTwoSided.Formal.G21L3.quad_order
#print axioms SimpleTwoSided.Formal.G21L3.quad_order
#check @SimpleTwoSided.Formal.G21L3.quad_cut
#print axioms SimpleTwoSided.Formal.G21L3.quad_cut
#check @SimpleTwoSided.G21.T
#print axioms SimpleTwoSided.G21.T
#check @SimpleTwoSided.G21.wt
#print axioms SimpleTwoSided.G21.wt
#check @SimpleTwoSided.G21.subst3
#print axioms SimpleTwoSided.G21.subst3
#check @SimpleTwoSided.G21.pack
#print axioms SimpleTwoSided.G21.pack
#check @SimpleTwoSided.G21.weight3
#print axioms SimpleTwoSided.G21.weight3
#check @SimpleTwoSided.G21.monomial3
#print axioms SimpleTwoSided.G21.monomial3
#check @SimpleTwoSided.G21.eval_pack
#print axioms SimpleTwoSided.G21.eval_pack
#check @SimpleTwoSided.G21.pack_add
#print axioms SimpleTwoSided.G21.pack_add
#check @SimpleTwoSided.G21.pack_single
#print axioms SimpleTwoSided.G21.pack_single
#check @SimpleTwoSided.G21.triple
#print axioms SimpleTwoSided.G21.triple
#check @SimpleTwoSided.G21.triple_eq
#print axioms SimpleTwoSided.G21.triple_eq
#check @SimpleTwoSided.G21.read3
#print axioms SimpleTwoSided.G21.read3
#check @SimpleTwoSided.G21.pack_read
#print axioms SimpleTwoSided.G21.pack_read
#check @SimpleTwoSided.G21.represented
#print axioms SimpleTwoSided.G21.represented
#check @SimpleTwoSided.G21.pack_congr
#print axioms SimpleTwoSided.G21.pack_congr
#check @SimpleTwoSided.G21.subst3_injective
#print axioms SimpleTwoSided.G21.subst3_injective
#check @SimpleTwoSided.G21.cross_weight
#print axioms SimpleTwoSided.G21.cross_weight
#check @SimpleTwoSided.G21.cell
#print axioms SimpleTwoSided.G21.cell
#check @SimpleTwoSided.G21.cell_sum
#print axioms SimpleTwoSided.G21.cell_sum
#check @SimpleTwoSided.G21.cell_scale
#print axioms SimpleTwoSided.G21.cell_scale
#check @SimpleTwoSided.G21.cell_mono
#print axioms SimpleTwoSided.G21.cell_mono
#check @SimpleTwoSided.G21.exp_eq
#print axioms SimpleTwoSided.G21.exp_eq
#check @SimpleTwoSided.G21.cell_coeff
#print axioms SimpleTwoSided.G21.cell_coeff
#check @SimpleTwoSided.G21.cells_ext
#print axioms SimpleTwoSided.G21.cells_ext
#check @SimpleTwoSided.G21.piece
#print axioms SimpleTwoSided.G21.piece
#check @SimpleTwoSided.G21.piece_mul
#print axioms SimpleTwoSided.G21.piece_mul
#check @SimpleTwoSided.G21.basis_pieces
#print axioms SimpleTwoSided.G21.basis_pieces
#check @SimpleTwoSided.G21.piece_cell
#print axioms SimpleTwoSided.G21.piece_cell
#check @SimpleTwoSided.G21.piece_swap
#print axioms SimpleTwoSided.G21.piece_swap
#check @SimpleTwoSided.G21.piece_reflect
#print axioms SimpleTwoSided.G21.piece_reflect
#check @SimpleTwoSided.G21.piece_out
#print axioms SimpleTwoSided.G21.piece_out
#check @SimpleTwoSided.G21.Square
#print axioms SimpleTwoSided.G21.Square
#check @SimpleTwoSided.G21.refl_sum
#print axioms SimpleTwoSided.G21.refl_sum
#check @SimpleTwoSided.G21.product_square
#print axioms SimpleTwoSided.G21.product_square
#check @SimpleTwoSided.G21.square_sum
#print axioms SimpleTwoSided.G21.square_sum
#check @SimpleTwoSided.G21.square_scale
#print axioms SimpleTwoSided.G21.square_scale
#check @SimpleTwoSided.G21.expansion_square
#print axioms SimpleTwoSided.G21.expansion_square
#check @SimpleTwoSided.G21.square_ext
#print axioms SimpleTwoSided.G21.square_ext
#check @SimpleTwoSided.G21.fullQ
#print axioms SimpleTwoSided.G21.fullQ
#check @SimpleTwoSided.G21.fullZ
#print axioms SimpleTwoSided.G21.fullZ
#check @SimpleTwoSided.Examples.point
#print axioms SimpleTwoSided.Examples.point
#check @SimpleTwoSided.Examples.pointExpansion
#print axioms SimpleTwoSided.Examples.pointExpansion
#check @SimpleTwoSided.Examples.addExpansion
#print axioms SimpleTwoSided.Examples.addExpansion
#check @SimpleTwoSided.Examples.gamma4
#print axioms SimpleTwoSided.Examples.gamma4
#check @SimpleTwoSided.Examples.gamma5
#print axioms SimpleTwoSided.Examples.gamma5
#check @SimpleTwoSided.Examples.gamma6
#print axioms SimpleTwoSided.Examples.gamma6
#check @SimpleTwoSided.Examples.expansion4
#print axioms SimpleTwoSided.Examples.expansion4
#check @SimpleTwoSided.Examples.expansion5
#print axioms SimpleTwoSided.Examples.expansion5
#check @SimpleTwoSided.Examples.expansion6
#print axioms SimpleTwoSided.Examples.expansion6
#check @SimpleTwoSided.Examples.coordinates4
#print axioms SimpleTwoSided.Examples.coordinates4
#check @SimpleTwoSided.Examples.coordinates5
#print axioms SimpleTwoSided.Examples.coordinates5
#check @SimpleTwoSided.Examples.coordinates6
#print axioms SimpleTwoSided.Examples.coordinates6
#check @SimpleTwoSided.Examples.first
#print axioms SimpleTwoSided.Examples.first
#check @SimpleTwoSided.Examples.words
#print axioms SimpleTwoSided.Examples.words
#check @SimpleTwoSided.Examples.simpleFirst
#print axioms SimpleTwoSided.Examples.simpleFirst
#check @SimpleTwoSided.Examples.simpleSecond
#print axioms SimpleTwoSided.Examples.simpleSecond
#check @SimpleTwoSided.Examples.descents
#print axioms SimpleTwoSided.Examples.descents
#check @SimpleTwoSided.Examples.first_ne
#print axioms SimpleTwoSided.Examples.first_ne
#check @SimpleTwoSided.Examples.countByEval
#print axioms SimpleTwoSided.Examples.countByEval
#check @SimpleTwoSided.Examples.count4
#print axioms SimpleTwoSided.Examples.count4
#check @SimpleTwoSided.Examples.onlyTwo
#print axioms SimpleTwoSided.Examples.onlyTwo
#check @SimpleTwoSided.Examples.pairContribution
#print axioms SimpleTwoSided.Examples.pairContribution
#check @SimpleTwoSided.G21.Perm
#print axioms SimpleTwoSided.G21.Perm
#check @SimpleTwoSided.G21.compVal
#print axioms SimpleTwoSided.G21.compVal
#check @SimpleTwoSided.G21.compPos
#print axioms SimpleTwoSided.G21.compPos
#check @SimpleTwoSided.G21.compVal_inv
#print axioms SimpleTwoSided.G21.compVal_inv
#check @SimpleTwoSided.G21.compVal_symm
#print axioms SimpleTwoSided.G21.compVal_symm
#check @SimpleTwoSided.G21.simple_inv
#print axioms SimpleTwoSided.G21.simple_inv
#check @SimpleTwoSided.G21.simple_comp
#print axioms SimpleTwoSided.G21.simple_comp
#check @SimpleTwoSided.G21.bound
#print axioms SimpleTwoSided.G21.bound
#check @SimpleTwoSided.G21.seq_val
#print axioms SimpleTwoSided.G21.seq_val
#check @SimpleTwoSided.G21.seq_pos
#print axioms SimpleTwoSided.G21.seq_pos
#check @SimpleTwoSided.G21.val_flip
#print axioms SimpleTwoSided.G21.val_flip
#check @SimpleTwoSided.G21.pos_flip
#print axioms SimpleTwoSided.G21.pos_flip
#check @SimpleTwoSided.G21.flag
#print axioms SimpleTwoSided.G21.flag
#check @SimpleTwoSided.G21.desc_sum
#print axioms SimpleTwoSided.G21.desc_sum
#check @SimpleTwoSided.G21.flip_sum
#print axioms SimpleTwoSided.G21.flip_sum
#check @SimpleTwoSided.G21.desc_val
#print axioms SimpleTwoSided.G21.desc_val
#check @SimpleTwoSided.G21.desc_inv_val
#print axioms SimpleTwoSided.G21.desc_inv_val
#check @SimpleTwoSided.G21.hit
#print axioms SimpleTwoSided.G21.hit
#check @SimpleTwoSided.G21.cell_enum
#print axioms SimpleTwoSided.G21.cell_enum
#check @SimpleTwoSided.G21.hit_swap
#print axioms SimpleTwoSided.G21.hit_swap
#check @SimpleTwoSided.G21.hit_comp
#print axioms SimpleTwoSided.G21.hit_comp
#check @SimpleTwoSided.G21.enum_square
#print axioms SimpleTwoSided.G21.enum_square
#check @SimpleTwoSided.G21.gammaZ
#print axioms SimpleTwoSided.G21.gammaZ
#check @SimpleTwoSided.G21.enum_signed
#print axioms SimpleTwoSided.G21.enum_signed
#check @SimpleTwoSided.G21.recover_signed
#print axioms SimpleTwoSided.G21.recover_signed
#check @SimpleTwoSided.G21.Reach
#print axioms SimpleTwoSided.G21.Reach
#check @SimpleTwoSided.G21.reach_bounds
#print axioms SimpleTwoSided.G21.reach_bounds
#check @SimpleTwoSided.G21.representative
#print axioms SimpleTwoSided.G21.representative
#check @SimpleTwoSided.G21.lowest_row
#print axioms SimpleTwoSided.G21.lowest_row
#check @SimpleTwoSided.Examples.Rows.R
#print axioms SimpleTwoSided.Examples.Rows.R
#check @SimpleTwoSided.Examples.Rows.a
#print axioms SimpleTwoSided.Examples.Rows.a
#check @SimpleTwoSided.Examples.Rows.b
#print axioms SimpleTwoSided.Examples.Rows.b
#check @SimpleTwoSided.Examples.Rows.c
#print axioms SimpleTwoSided.Examples.Rows.c
#check @SimpleTwoSided.Examples.Rows.reprAt
#print axioms SimpleTwoSided.Examples.Rows.reprAt
#check @SimpleTwoSided.Examples.Rows.reprPoint
#print axioms SimpleTwoSided.Examples.Rows.reprPoint
#check @SimpleTwoSided.Examples.Rows.reprAdd
#print axioms SimpleTwoSided.Examples.Rows.reprAdd
#check @SimpleTwoSided.Examples.Rows.g4
#print axioms SimpleTwoSided.Examples.Rows.g4
#check @SimpleTwoSided.Examples.Rows.g6
#print axioms SimpleTwoSided.Examples.Rows.g6
#check @SimpleTwoSided.Examples.Rows.sub
#print axioms SimpleTwoSided.Examples.Rows.sub
#check @SimpleTwoSided.Examples.Rows.substVars
#print axioms SimpleTwoSided.Examples.Rows.substVars
#check @SimpleTwoSided.Examples.Rows.substRepr
#print axioms SimpleTwoSided.Examples.Rows.substRepr
#check @SimpleTwoSided.Examples.Rows.P4
#print axioms SimpleTwoSided.Examples.Rows.P4
#check @SimpleTwoSided.Examples.Rows.T4
#print axioms SimpleTwoSided.Examples.Rows.T4
#check @SimpleTwoSided.Examples.Rows.derivatives
#print axioms SimpleTwoSided.Examples.Rows.derivatives
#check @SimpleTwoSided.Examples.Rows.rowB
#print axioms SimpleTwoSided.Examples.Rows.rowB
#check @SimpleTwoSided.Examples.Rows.rowR
#print axioms SimpleTwoSided.Examples.Rows.rowR
#check @SimpleTwoSided.Examples.Rows.rowM
#print axioms SimpleTwoSided.Examples.Rows.rowM
#check @SimpleTwoSided.Examples.Rows.rowB_eq
#print axioms SimpleTwoSided.Examples.Rows.rowB_eq
#check @SimpleTwoSided.Examples.Rows.rowR_eq
#print axioms SimpleTwoSided.Examples.Rows.rowR_eq
#check @SimpleTwoSided.Examples.Rows.rowM_eq
#print axioms SimpleTwoSided.Examples.Rows.rowM_eq
#check @SimpleTwoSided.Examples.Rows.total
#print axioms SimpleTwoSided.Examples.Rows.total
#check @SimpleTwoSided.Examples.Rows.matchRows
#print axioms SimpleTwoSided.Examples.Rows.matchRows
#check @SimpleTwoSided.Examples.Rows.matchTotal
#print axioms SimpleTwoSided.Examples.Rows.matchTotal
#check @SimpleTwoSided.G21.Allowed
#print axioms SimpleTwoSided.G21.Allowed
#check @SimpleTwoSided.G21.gain
#print axioms SimpleTwoSided.G21.gain
#check @SimpleTwoSided.G21.transport
#print axioms SimpleTwoSided.G21.transport
#check @SimpleTwoSided.G21.enum_allowed
#print axioms SimpleTwoSided.G21.enum_allowed
#check @SimpleTwoSided.G21.basis_allowed
#print axioms SimpleTwoSided.G21.basis_allowed
#check @SimpleTwoSided.G21.entry_allowed
#print axioms SimpleTwoSided.G21.entry_allowed
#check @SimpleTwoSided.G21.allowed_induction
#print axioms SimpleTwoSided.G21.allowed_induction
#check @SimpleTwoSided.G21.signed_support
#print axioms SimpleTwoSided.G21.signed_support
#check @SimpleTwoSided.G21.int_support
#print axioms SimpleTwoSided.G21.int_support
#check @SimpleTwoSided.G21.gammaZ_support
#print axioms SimpleTwoSided.G21.gammaZ_support
#check @SimpleTwoSided.G21.ZPoly
#print axioms SimpleTwoSided.G21.ZPoly
#check @SimpleTwoSided.G21.fromNat
#print axioms SimpleTwoSided.G21.fromNat
#check @SimpleTwoSided.G21.toRat
#print axioms SimpleTwoSided.G21.toRat
#check @SimpleTwoSided.G21.throughZ
#print axioms SimpleTwoSided.G21.throughZ
#check @SimpleTwoSided.G21.toRat_inj
#print axioms SimpleTwoSided.G21.toRat_inj
#check @SimpleTwoSided.G21.intExpansion
#print axioms SimpleTwoSided.G21.intExpansion
#check @SimpleTwoSided.G21.toRat_sum
#print axioms SimpleTwoSided.G21.toRat_sum
#check @SimpleTwoSided.G21.intExpansion_unique
#print axioms SimpleTwoSided.G21.intExpansion_unique
#check @SimpleTwoSided.G21.integer_identity
#print axioms SimpleTwoSided.G21.integer_identity
#check @SimpleTwoSided.G21.atPair
#print axioms SimpleTwoSided.G21.atPair
#check @SimpleTwoSided.G21.cell_atPair
#print axioms SimpleTwoSided.G21.cell_atPair
#check @SimpleTwoSided.G21.integer_square
#print axioms SimpleTwoSided.G21.integer_square
#check @SimpleTwoSided.G21.pack_weight
#print axioms SimpleTwoSided.G21.pack_weight
#check @SimpleTwoSided.G21.signedLift
#print axioms SimpleTwoSided.G21.signedLift
#check @SimpleTwoSided.G21.signedLift_spec
#print axioms SimpleTwoSided.G21.signedLift_spec
#check @SimpleTwoSided.G21.identify_lift
#print axioms SimpleTwoSided.G21.identify_lift
#check @SimpleTwoSided.G21.identify_coeff
#print axioms SimpleTwoSided.G21.identify_coeff
#check @SimpleTwoSided.G21.gammaZ_nonnegative
#print axioms SimpleTwoSided.G21.gammaZ_nonnegative
#check @SimpleTwoSided.G21.recover_coeff
#print axioms SimpleTwoSided.G21.recover_coeff
#check @SimpleTwoSided.G21.recover_nonneg
#print axioms SimpleTwoSided.G21.recover_nonneg
#check @SimpleTwoSided.G21.negativeTest
#print axioms SimpleTwoSided.G21.negativeTest
#check @SimpleTwoSided.G21.test_weight
#print axioms SimpleTwoSided.G21.test_weight
#check @SimpleTwoSided.G21.test_eval
#print axioms SimpleTwoSided.G21.test_eval
#check @SimpleTwoSided.G21.test_coeff
#print axioms SimpleTwoSided.G21.test_coeff
#check @SimpleTwoSided.G21.negative_pivot
#print axioms SimpleTwoSided.G21.negative_pivot
#check @SimpleTwoSided.G21.test_data
#print axioms SimpleTwoSided.G21.test_data
#check @SimpleTwoSided.G21.solver_negative
#print axioms SimpleTwoSided.G21.solver_negative
#check @SimpleTwoSided.G21H.main
#print axioms SimpleTwoSided.G21H.main
#check @no_simple_counterexample
#print axioms no_simple_counterexample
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
#check @SimpleTwoSided.G21H.Index
#print axioms SimpleTwoSided.G21H.Index
#check @SimpleTwoSided.G21H.extend
#print axioms SimpleTwoSided.G21H.extend
#check @SimpleTwoSided.G21H.restrict_expansion
#print axioms SimpleTwoSided.G21H.restrict_expansion
#check @SimpleTwoSided.G21H.triangle
#print axioms SimpleTwoSided.G21H.triangle
#check @SimpleTwoSided.Seat.word
#print axioms SimpleTwoSided.Seat.word
#check @SimpleTwoSided.Seat.cuts
#print axioms SimpleTwoSided.Seat.cuts
#check @SimpleTwoSided.Seat.rowA
#print axioms SimpleTwoSided.Seat.rowA
#check @SimpleTwoSided.Seat.rowB
#print axioms SimpleTwoSided.Seat.rowB
#check @SimpleTwoSided.Seat.path
#print axioms SimpleTwoSided.Seat.path
#check @SimpleTwoSided.Seat.alt
#print axioms SimpleTwoSided.Seat.alt
#check @SimpleTwoSided.Seat.contrast
#print axioms SimpleTwoSided.Seat.contrast
#check @SimpleTwoSided.Seat.left
#print axioms SimpleTwoSided.Seat.left
#check @SimpleTwoSided.Seat.right
#print axioms SimpleTwoSided.Seat.right
#check @SimpleTwoSided.Seat.five
#print axioms SimpleTwoSided.Seat.five
#check @SimpleTwoSided.Seat.interval4
#print axioms SimpleTwoSided.Seat.interval4
#check @SimpleTwoSided.Seat.leftTest
#print axioms SimpleTwoSided.Seat.leftTest
#check @SimpleTwoSided.Seat.rightTest
#print axioms SimpleTwoSided.Seat.rightTest
#check @SimpleTwoSided.Seat.edgeLoss
#print axioms SimpleTwoSided.Seat.edgeLoss
#check @SimpleTwoSided.Seat.noGlobal
#print axioms SimpleTwoSided.Seat.noGlobal
#check @SimpleTwoSided.Seat.offTriangle
#print axioms SimpleTwoSided.Seat.offTriangle
#check @SimpleTwoSided.Seat.fullFour
#print axioms SimpleTwoSided.Seat.fullFour
#check @SimpleTwoSided.Seat.comparison
#print axioms SimpleTwoSided.Seat.comparison
#check @SimpleTwoSided.Seat.inverseUnique
#print axioms SimpleTwoSided.Seat.inverseUnique
#check @SimpleTwoSided.Seat.inverseRelation
#print axioms SimpleTwoSided.Seat.inverseRelation
#check @SimpleTwoSided.Seat.gridCoeff
#print axioms SimpleTwoSided.Seat.gridCoeff
#check @SimpleTwoSided.Seat.inverseRec
#print axioms SimpleTwoSided.Seat.inverseRec
#check @SimpleTwoSided.Seat.raw
#print axioms SimpleTwoSided.Seat.raw
#check @SimpleTwoSided.Seat.correctionFour
#print axioms SimpleTwoSided.Seat.correctionFour
#check @SimpleTwoSided.Seat.oneLinear
#print axioms SimpleTwoSided.Seat.oneLinear
#check @SimpleTwoSided.Seat.linearP
#print axioms SimpleTwoSided.Seat.linearP
#check @SimpleTwoSided.Seat.linearOne
#print axioms SimpleTwoSided.Seat.linearOne
#check @SimpleTwoSided.Seat.gainBoth
#print axioms SimpleTwoSided.Seat.gainBoth
#check @SimpleTwoSided.Seat.legalSupport
#print axioms SimpleTwoSided.Seat.legalSupport
#check @SimpleTwoSided.Seat.tableActual
#print axioms SimpleTwoSided.Seat.tableActual
#check @SimpleTwoSided.Seat.intervalFiber
#print axioms SimpleTwoSided.Seat.intervalFiber
#check @SimpleTwoSided.Seat.fiberProper
#print axioms SimpleTwoSided.Seat.fiberProper
#check @SimpleTwoSided.Seat.kernelSeries
#print axioms SimpleTwoSided.Seat.kernelSeries
#check @SimpleTwoSided.Seat.kernelStep
#print axioms SimpleTwoSided.Seat.kernelStep
#check @SimpleTwoSided.Seat.kernelPower
#print axioms SimpleTwoSided.Seat.kernelPower
#check @SimpleTwoSided.Seat.fiberInterval
#print axioms SimpleTwoSided.Seat.fiberInterval
#check @SimpleTwoSided.Seat.geomIndependent
#print axioms SimpleTwoSided.Seat.geomIndependent
#check @SimpleTwoSided.Seat.jetDelay
#print axioms SimpleTwoSided.Seat.jetDelay
#check @SimpleTwoSided.Seat.delayedTerms
#print axioms SimpleTwoSided.Seat.delayedTerms
#check @SimpleTwoSided.Seat.delayedRatio
#print axioms SimpleTwoSided.Seat.delayedRatio
#check @SimpleTwoSided.Paper.NN
#print axioms SimpleTwoSided.Paper.NN
#check @SimpleTwoSided.Paper.plus
#print axioms SimpleTwoSided.Paper.plus
#check @SimpleTwoSided.Paper.times
#print axioms SimpleTwoSided.Paper.times
#check @SimpleTwoSided.Paper.nnOne
#print axioms SimpleTwoSided.Paper.nnOne
#check @SimpleTwoSided.Paper.nnPow
#print axioms SimpleTwoSided.Paper.nnPow
#check @SimpleTwoSided.Paper.nnX
#print axioms SimpleTwoSided.Paper.nnX
#check @SimpleTwoSided.Paper.nnP
#print axioms SimpleTwoSided.Paper.nnP
#check @SimpleTwoSided.Paper.nnY
#print axioms SimpleTwoSided.Paper.nnY
#check @SimpleTwoSided.Paper.nnZ
#print axioms SimpleTwoSided.Paper.nnZ
#check @SimpleTwoSided.Paper.nnA
#print axioms SimpleTwoSided.Paper.nnA
#check @SimpleTwoSided.Paper.nn4
#print axioms SimpleTwoSided.Paper.nn4
#check @SimpleTwoSided.Paper.nnInv
#print axioms SimpleTwoSided.Paper.nnInv
#check @SimpleTwoSided.Paper.nnK
#print axioms SimpleTwoSided.Paper.nnK
#check @SimpleTwoSided.Paper.firstFactor
#print axioms SimpleTwoSided.Paper.firstFactor
#check @SimpleTwoSided.Paper.quot
#print axioms SimpleTwoSided.Paper.quot
#check @SimpleTwoSided.Paper.natAt
#print axioms SimpleTwoSided.Paper.natAt
#check @SimpleTwoSided.Paper.linearSigned
#print axioms SimpleTwoSided.Paper.linearSigned
#check @SimpleTwoSided.Paper.inductionRows
#print axioms SimpleTwoSided.Paper.inductionRows
#check @SimpleTwoSided.Paper.triangle
#print axioms SimpleTwoSided.Paper.triangle
