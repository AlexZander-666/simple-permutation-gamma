import Link
namespace SimpleTwoSided.G21
noncomputable section
open MvPolynomial Bridge

/-- Direct coefficient recovery from an arbitrary homogeneous representative. -/
theorem recover_coeff {n : ℕ} {F : T}
    (hw : IsWeightedHomogeneous wt F (n-1)) (he : subst3 F = enumQ n) :
    ∀ i j, 2*i+j ≤ n-1 → coeff (triple (n-1) i j) F = (gammaZ n i j : ℚ) :=
  identify_coeff (f := read3 (n-1) F) ((congrArg subst3 (pack_read hw)).trans he)

theorem recover_nonneg {n : ℕ} {F : T}
    (hw : IsWeightedHomogeneous wt F (n-1)) (he : subst3 F = enumQ n)
    (hF : ∀ d, 0 ≤ coeff d F) :
    ∀ i j, 2*i+j ≤ n-1 → 0 ≤ gammaZ n i j :=
  fun i j hij =>
    have hq : (0 : ℚ) ≤ (gammaZ n i j : ℚ) :=
      (hF _).trans (recover_coeff hw he i j hij).le
    by exact_mod_cast hq

/-- A genuine negative pivot. The symmetric polynomial s²+t² has the
    weight-two lift y²−2p, even though all its ordinary coefficients are nonnegative. -/
def negativeTest : T := X 1 ^ 2 - C (2 : ℚ) * X 0

theorem test_weight : IsWeightedHomogeneous wt negativeTest 2 :=
  have a : IsWeightedHomogeneous wt ((X 1 : T)^2) 2 :=
    (isWeightedHomogeneous_X ℚ wt 1).pow 2
  a.sub ((isWeightedHomogeneous_X ℚ wt 0).C_mul 2)

theorem test_eval : subst3 negativeTest = u^2 + v^2 := by
  simp [negativeTest, subst3, y, p, map_ofNat]
  ring

theorem test_coeff : coeff (triple 2 1 0) negativeTest = -2 := by
  simp [negativeTest, triple, X_pow_eq_monomial, coeff_sub, coeff_C_mul,
    coeff_X, coeff_monomial]
  exact fun h => absurd (congrArg (fun d : Fin 3 →₀ ℕ => d 0) h) (by simp)

/-- Uniqueness forces the negative pivot. -/
theorem negative_pivot {f : ℕ → ℕ → ℤ}
    (h : ratExpansion 2 (castZ f) = u^2 + v^2) : f 1 0 = -2 :=
  have e : ratExpansion 2 (castZ f) = ratExpansion 2 (read3 2 negativeTest) :=
    h.trans (test_eval.symm.trans (((congrArg subst3 (pack_read test_weight)).symm).trans
      (eval_pack _ _)))
  have hf : (f 1 0 : ℚ) = -2 := (rat_unique e 1 0 (by decide)).trans test_coeff
  by exact_mod_cast hf

theorem test_data (i j : ℕ) : probeQ i j (u^2+v^2) =
    ((if i=0 ∧ j=2 then 1 else 0 : ℤ) : ℚ) :=
  have a : cell i (i+j) (u^2) = 0 := by
    simpa only [pow_zero, mul_one, if_neg (show ¬(i=2 ∧ i+j=0) by omega)] using cell_mono i (i+j) 2 0
  have b : cell i (i+j) (v^2) = if i=0 ∧ j=2 then 1 else 0 := by
    simpa only [pow_zero, one_mul, show (i=0 ∧ i+j=2) ↔ (i=0 ∧ j=2) by omega]
      using cell_mono i (i+j) 0 2
  have c : cell i (i+j) (u^2+v^2) = cell i (i+j) (u^2) + cell i (i+j) (v^2) :=
    by simp [cell]
  c.trans (by simp [a,b, apply_ite Int.cast])

theorem solver_negative :
    solve (lowerZ 2) (fun i j => if i=0 ∧ j=2 then 1 else 0) 1 0 = -2 :=
  have he : ratExpansion 2 (read3 2 negativeTest) = u^2+v^2 :=
    (eval_pack _ _).symm.trans ((congrArg subst3 (pack_read test_weight)).trans test_eval)
  have hs : Square 2 (u^2+v^2) := he ▸ expansion_square 2 (read3 2 negativeTest)
  negative_pivot (fullZ hs (fun i j => if i=0 ∧ j=2 then 1 else 0)
    (fun i j _ => test_data i j)).symm

#print axioms recover_coeff
#print axioms recover_nonneg
#print axioms solver_negative
end
end SimpleTwoSided.G21
