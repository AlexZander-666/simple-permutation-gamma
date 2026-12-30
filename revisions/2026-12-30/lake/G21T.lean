import G21TFactors

/-! From the manuscript rows to the original simple-permutation enumerator. -/
namespace SimpleTwoSided.G21T
open G21 G21F Formal PowerSeries
noncomputable section

/-- The first row is unique at weight 5. The operator itself acts in s,t. -/
theorem table_six {f : G21.T} (hw : MvPolynomial.IsWeightedHomogeneous wt f 5)
    (he : subst3 f = linear 5 (coeff 5 S)) :
    f = cols 0 2 4 ∧ coeff 6 rationalPart = cols 0 1 4 ∧
      coeff 6 crossPart = cols 1 2 6 ∧ coeff 6 G = cols 1 5 14 :=
  ⟨subst3_injective 5 hw (cols_wt 0 2 4)
    (he.trans ((congrArg (linear 5) (coeff_S 5)).trans linear_row.symm)),
    rational_row, cross_row, total_row⟩

/-- The signed coordinates from elimination, including the unlisted zeros. -/
theorem signed_six (i j : ℕ) (h : 2*i+j ≤ 5) :
    (gammaZ 6 i j : ℚ) = (if i=1 ∧ j=2 then 1 else 0) +
      (if i=2 ∧ j=0 then 5 else 0) + (if i=2 ∧ j=1 then 14 else 0) :=
  (gamma_row (n:=6) (i:=i) (j:=j) (by decide) h).symm.trans
    ((congrArg (read3 5 · i j) total_row).trans (read_cols 1 5 14 i j))

theorem s_six_from_rows : coeff 6 S = p*y^2*z + 5*p^2*z + 14*p^2*y :=
  (congrArg (coeff 6) ev_G.symm).trans ((coeff_ev 6 G).trans
    ((congrArg subst3 total_row).trans (by simp [subst_cols, map_ofNat, mul_assoc])))

theorem enum_from_rows : enumerator 6 =
    (s*t)*(s+t)^2*(1+s*t) + 5*(s*t)^2*(1+s*t) + 14*(s*t)^2*(s+t) :=
  Examples.fromCoeff (by decide) _ (s_six_from_rows.trans
    (by simp [z, p, y, u, v, liftP, s, t, map_ofNat]))

theorem value_from_rows : Examples.at23 (enumerator 6) = 4830 := by
  rw [enum_from_rows, map_add, map_add, Examples.values_six.1,
    Examples.values_six.2.1, Examples.values_six.2.2]

end
end SimpleTwoSided.G21T
