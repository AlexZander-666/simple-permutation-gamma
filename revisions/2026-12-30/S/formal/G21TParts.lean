import G21TColumns

/-! The two nonlinear contributions before evaluation, in the notation of G21F. -/
namespace SimpleTwoSided.G21T
open G21 G21F Formal Formal.G21L3 PowerSeries
noncomputable section

def rationalPart : Tri :=
  invOfUnit cc 1 * (var3 0 * X^4 * (var3 1 + 4*var3 0*X + var3 0*var3 2*X^2))

def crossPart : Tri :=
  invOfUnit cc 1 * (var3 0 * X^2 * (kk₁ * gp G + kk₂ * gt G))

theorem grade_rat : Grade (-1) rationalPart :=
  grade_cc.inv.mul ((grade_p.mul (Grade.x.pow 4)).mul
    ((grade_y.add ((Grade.four.mul grade_p).mul Grade.x)).add
      ((grade_p.mul grade_z).mul (Grade.x.pow 2))))

theorem grade_cross : Grade (-1) crossPart :=
  grade_cc.inv.mul ((grade_p.mul (Grade.x.pow 2)).mul
    ((grade_kk₁.mul grade_G.p).add (grade_kk₂.mul grade_G.t)))

theorem ev_rat : ev rationalPart = Examples.purePart := by
  simp only [rationalPart, map_mul, map_pow, map_ofNat, map_add, ev_invC, ep, ey, ez, ex,
    Examples.purePart, Examples.invDen, invC, base0]

theorem ev_cross : ev crossPart = Examples.mixedPart := by
  simp only [crossPart, map_mul, map_pow, map_add, ev_invC, ep, ex, ev_kk₁, ev_kk₂,
    Examples.mixedPart, Examples.invDen, invC, Examples.cross, signed_jets.1,
    signed_jets.2, mix_jet]

theorem ev_quotient : ev (quot3 G) = Formal.Z :=
  eq_sub_of_add_eq' independent_master.symm

/-- The other numerator terms and the feedback in the denominator do not
contribute through degree six, even before applying the substitution. -/
theorem low_quotient (k : ℕ) (hk : k < 7) :
    coeff k (quot3 G) = coeff k (rationalPart + crossPart) :=
  subst3_injective (k-1) ((grade_quot grade_G).minus_one k)
    ((grade_rat.add grade_cross).minus_one k)
    (by rw [← coeff_ev, ← coeff_ev, ev_quotient, map_add ev, ev_rat, ev_cross, Examples.lowZ k hk])

/-- First row, with the actual fifth coefficient as input to B₅. -/
theorem linear_row : subst3 (cols 0 2 4) = linear 5 (small 5) := by
  simpa [subst_cols, map_ofNat, mul_assoc] using Examples.table6.1.symm

/-- Second row, including the x² term of the reciprocal of C. -/
theorem rational_row : coeff 6 rationalPart = cols 0 1 4 :=
  subst3_injective 5 (grade_rat.minus_one 6) (cols_wt 0 1 4)
    (by simpa [← coeff_ev, ev_rat, subst_cols, map_ofNat, mul_assoc] using Examples.pure6)

/-- Third row. Its mixed derivative series is exactly the one used in N. -/
theorem cross_row : coeff 6 crossPart = cols 1 2 6 :=
  subst3_injective 5 (grade_cross.minus_one 6) (cols_wt 1 2 6)
    (by simpa [← coeff_ev, ev_cross, subst_cols, map_ofNat, mul_assoc] using Examples.mixed6)

theorem split_six : coeff 6 G = cols 0 2 4 + (coeff 6 rationalPart + coeff 6 crossPart) :=
  (row_identity 5 (cols_wt 0 2 4) linear_row).trans
    (congrArg (cols 0 2 4 + ·) ((quotient_unchanged 6 6 (by decide)).symm.trans
      ((low_quotient 6 (by decide)).trans (map_add (coeff 6) _ _))))

theorem total_row : coeff 6 G = cols 1 5 14 :=
  split_six.trans ((congrArg (cols 0 2 4 + ·) (congrArg₂ (· + ·) rational_row cross_row)).trans
    sum_cols)

end
end SimpleTwoSided.G21T
