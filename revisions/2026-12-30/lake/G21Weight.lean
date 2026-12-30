import G21Deriv

/-! Weights are checked before substitution. Integer grading also enforces
vanishing when the requested polynomial degree would be negative. -/
namespace SimpleTwoSided.G21F
open G21 PowerSeries
noncomputable section

def wz (i : Fin 3) : ℤ := wt i
def Grade (a : ℤ) (F : Tri) : Prop :=
  ∀ n : ℕ, MvPolynomial.IsWeightedHomogeneous wz (coeff n F) ((n : ℤ) + a)

theorem cast_weight (m : Fin 3 →₀ ℕ) :
    Finsupp.weight wz m = (Finsupp.weight wt m : ℤ) := by
  simp [Finsupp.weight_eq_sum, wz]

namespace Grade
variable {a b : ℤ} {F H : Tri}

theorem support (h : Grade a F) {n : ℕ} {m : Fin 3 →₀ ℕ}
    (hm : MvPolynomial.coeff m (coeff n F) ≠ 0) :
    2 * (m 0 : ℤ) + m 1 + m 2 - n = a := by
  have e := h n hm
  rw [cast_weight, weight3] at e
  omega

theorem natural (h : Grade a F) {n k : ℕ} (hk : (n : ℤ) + a = k) :
    MvPolynomial.IsWeightedHomogeneous wt (coeff n F) k := by
  intro m hm
  have e := h n hm
  rw [cast_weight, hk] at e
  exact Int.ofNat_inj.mp e

theorem add (h : Grade a F) (g : Grade a H) : Grade a (F+H) := by
  intro n
  rw [map_add]
  exact (h n).add (g n)

theorem sub (h : Grade a F) (g : Grade a H) : Grade a (F-H) := by
  intro n
  rw [map_sub]
  exact (h n).sub (g n)

theorem mul (h : Grade a F) (g : Grade b H) : Grade (a+b) (F*H) := by
  intro n
  rw [coeff_mul]
  apply MvPolynomial.IsWeightedHomogeneous.sum
  rintro ⟨i,j⟩ hij
  have e : i+j = n := Finset.mem_antidiagonal.mp hij
  rw [show (n : ℤ)+(a+b) = (i+a)+(j+b) by omega]
  exact (h i).mul (g j)

theorem const {f : G21.T} (h : MvPolynomial.IsWeightedHomogeneous wz f a) :
    Grade a (C f) := by
  intro n
  rw [coeff_C]
  split
  · subst n
    simpa using h
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem x : Grade (-1) X := by
  intro n
  rw [coeff_X]
  split
  · subst n
    exact MvPolynomial.isWeightedHomogeneous_one _ _
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem one : Grade 0 1 := by simpa using const (MvPolynomial.isWeightedHomogeneous_one ℚ wz)
theorem two : Grade 0 2 := by simpa only [one_add_one_eq_two] using one.add one
theorem four : Grade 0 4 := by convert two.add two using 1; norm_num

theorem pow (h : Grade a F) (k : ℕ) : Grade (a*k) (F^k) := by
  induction k with
  | zero => simpa using one
  | succ k ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul h

theorem deriv (h : Grade a F) : Grade (a+1) (derivative G21.T F) := by
  intro n
  rw [coeff_derivative, ← Nat.cast_succ, mul_comm, ← nsmul_eq_mul,
    show (n : ℤ)+(a+1) = ((n+1 : ℕ) : ℤ)+a by omega]
  intro m hm
  apply h (n+1)
  intro hz
  apply hm
  rw [MvPolynomial.coeff_smul, hz, smul_zero]

theorem deriv_var (h : Grade a F) (j : Fin 3) : Grade (a-wz j) (part j F) := by
  intro n
  rw [coeff_part]
  exact (h n).pderiv (by omega)

theorem p (h : Grade (-1) F) : Grade (-3) (gp F) := h.deriv_var 0
theorem t (h : Grade (-1) F) : Grade (-2) (gt F) :=
  add (a := -2) (h.deriv_var 1) (h.deriv_var 2)

theorem cut (h : Grade a F) (k : ℕ) : Grade a (trunc k F) := by
  intro n
  rw [trunc, coeff_mk]
  split
  · exact h n
  · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

/-- Inversion with constant term 1 preserves degree zero by triangular recursion. -/
theorem inv (h : Grade 0 F) : Grade 0 (invOfUnit F 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [coeff_invOfUnit]
    split
    · subst n
      simpa using MvPolynomial.isWeightedHomogeneous_one ℚ wz
    · simp only [inv_one, Units.val_one, neg_one_mul]
      apply MvPolynomial.IsWeightedHomogeneous.neg
      apply MvPolynomial.IsWeightedHomogeneous.sum
      rintro ⟨i,j⟩ hij
      have e : i+j = n := Finset.mem_antidiagonal.mp hij
      split
      next hj =>
        rw [show (n : ℤ)+0 = (i+0 : ℤ)+(j+0 : ℤ) by omega]
        exact (h i).mul (ih j hj)
      next => exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

end Grade

theorem grade_G : Grade (-1) G := by
  intro n
  rw [row]
  split
  next hn =>
    intro m hm
    rw [cast_weight, (signedLift_spec n).1 hm]
    omega
  next => exact MvPolynomial.isWeightedHomogeneous_zero _ _ _

theorem grade_p : Grade 2 (var3 0) := Grade.const (MvPolynomial.isWeightedHomogeneous_X ℚ wz 0)
theorem grade_y : Grade 1 (var3 1) := Grade.const (MvPolynomial.isWeightedHomogeneous_X ℚ wz 1)
theorem grade_z : Grade 1 (var3 2) := Grade.const (MvPolynomial.isWeightedHomogeneous_X ℚ wz 2)

end
end SimpleTwoSided.G21F
