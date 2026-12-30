import GridTransform

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical
open MvPolynomial

def step (n : ℕ) (i : Fin 2) (f : Q) : Q :=
  (1 + (n:Q) * X i) * f + (1 - X i) * (X i * pderiv i f)

theorem step_add (n : ℕ) (i : Fin 2) (f g : Q) :
    step n i (f+g) = step n i f + step n i g := by
  simp only [step, map_add, mul_add]
  ring

theorem T_nat (l r : ℕ → ℚ) (n : ℕ) (f : Q) :
    T l r ((n:Q)*f) = (n:ℚ)*T l r f := by
  rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]

theorem T_step_mono (l r : ℕ → ℚ) (n : ℕ) (i : Fin 2) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    T l r (step n i (monomial m c)) =
     (1+(m i:ℚ))*T l r (monomial m c) + ((n:ℚ)-m i)*T l r (X i * monomial m c) := by
  rw [step, X_mul_pderiv_monomial, nsmul_eq_mul]
  have he (f : Q) :
      (1 + (n:Q) * X i) * f + (1 - X i) * ((m i:Q) * f) =
      (f + (m i:Q) * f) + ((n:Q)*(X i*f) - (m i:Q)*(X i*f)) := by ring
  rw [he, map_add, map_add, map_sub, T_nat, T_nat, T_nat]
  ring

theorem T_u (l r : ℕ → ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    T l r (X 0 * monomial m c) = c*(l (m 0+1)*r (m 1)) := by
  rw [X, monomial_mul, T_mono]
  simp [add_comm]

theorem T_v (l r : ℕ → ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    T l r (X 1 * monomial m c) = c*(l (m 0)*r (m 1+1)) := by
  rw [X, monomial_mul, T_mono]
  simp [add_comm]

theorem T_step_u (n a : ℕ) (r : ℕ → ℚ) (f : Q) :
    T (w (n+2) a) r (step n 0 f) = (1+(a:ℚ)) * T (w (n+1) a) r f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [step_add, map_add, hp, hq, map_add, mul_add]
  | monomial m c =>
    rw [T_step_mono, T_u, T_mono, T_mono]
    calc
      _ = ((1+(m 0:ℚ))*w (n+2) a (m 0) + ((n:ℚ)-m 0)*w (n+2) a (m 0+1)) *
          (c*r (m 1)) := by ring
      _ = _ := by rw [w_operator]; ring

theorem T_step_v (n b : ℕ) (l : ℕ → ℚ) (f : Q) :
    T l (w (n+2) b) (step n 1 f) = (1+(b:ℚ)) * T l (w (n+1) b) f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [step_add, map_add, hp, hq, map_add, mul_add]
  | monomial m c =>
    rw [T_step_mono, T_v, T_mono, T_mono]
    calc
      _ = ((1+(m 1:ℚ))*w (n+2) b (m 1) + ((n:ℚ)-m 1)*w (n+2) b (m 1+1)) *
          (c*l (m 0)) := by ring
      _ = _ := by rw [w_operator]; ring

theorem T_diff_u (k a : ℕ) (r : ℕ → ℚ) (f : Q) :
    T (w (k+1) a) r ((1-u)*f) = T (w k a) r f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial m c =>
    rw [u, sub_mul, one_mul, map_sub, T_u, T_mono, T_mono, w_succ k a (m 0)]
    ring

theorem T_diff_v (k b : ℕ) (l : ℕ → ℚ) (f : Q) :
    T l (w (k+1) b) ((1-v)*f) = T l (w k b) f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [mul_add, map_add, hp, hq, map_add]
  | monomial m c =>
    rw [v, sub_mul, one_mul, map_sub, T_v, T_mono, T_mono, w_succ k b (m 1)]
    ring

end
end SimpleTwoSided.Grid
