import InverseSeries

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

def geom (q : Q) : PS := mk fun n => (-q)^n

theorem geom_mul (q : Q) : (1+C q*X)*geom q = 1 := by
  apply PowerSeries.ext
  rintro (_|n)
  · rw [coeff_zero_eq_constantCoeff_apply, map_mul, map_add, map_one, map_mul,
      constantCoeff_X, mul_zero, add_zero, one_mul, ← coeff_zero_eq_constantCoeff_apply,
      geom, coeff_mk, pow_zero, coeff_zero_eq_constantCoeff_apply, map_one]
  rw [add_mul, one_mul, mul_assoc, map_add, coeff_C_mul, coeff_succ_X_mul,
    geom, coeff_mk, coeff_mk, coeff_one, if_neg (Nat.succ_ne_zero n), pow_succ]
  ring

theorem dx_geom (q : Q) : dx (X*geom q) = geom q ^ 2 := by
  have h := congrArg dx (geom_mul q)
  simp only [dx_mul, map_add, derivative_one, derivative_X, derivative_C, zero_mul,
    zero_add, mul_one] at h
  have hd : dx (geom q) = -(geom q)^2*C q := by
    apply deriv_recip (geom q) _ _ _ ((mul_comm _ _).trans (geom_mul q))
    rw [mul_comm, mul_comm (geom q), add_comm]
    exact h
  rw [dx_mul, derivative_X, hd]
  linear_combination -(geom q) * geom_mul q

theorem d_geom (i : Fin 2) (q : Q) :
    d i (X * geom q) = -X^2 * (C (MvPolynomial.pderiv i q)*geom q^2) := by
  have h := congrArg (d i) (geom_mul q)
  simp only [d_mul, map_add, d_one, d_X, d_C, mul_zero, zero_add, add_zero] at h
  have hd : d i (geom q) = -(geom q)^2*(C (MvPolynomial.pderiv i q)*X) := by
    apply deriv_recip (geom q) _ _ _ ((mul_comm _ _).trans (geom_mul q))
    rw [mul_comm, mul_comm (geom q), add_comm]
    exact h
  rw [d_mul, d_X, hd]
  ring

theorem coeff_geom_sq (q : Q) (n : ℕ) :
    coeff n (geom q^2) = (-q)^n*((n:Q)+1) := by
  rw [← dx_geom, coeff_derivative, coeff_succ_X_mul, geom, coeff_mk]

def R : PS := X*geom 1 + X*geom p - X
def A := (1+(X:PS))*(1+C p*X)
def den : PS := 1 - 4*C p*X^2 - 2*C p*C z*X^3 - C p^2*X^4

theorem A_mul_R : A*(R+X) = X*(1+C p*X)+X*(1+X) := by
  have h := geom_mul 1
  rw [map_one, one_mul] at h
  unfold A R
  linear_combination X*(1+C p*X)*h + X*(1+X)*geom_mul p

theorem A_ne : A ≠ 0 := by
  intro h
  have hz := congrArg constantCoeff h
  simp [A] at hz

theorem H_eq (hb : BlockGoal) : H = R - S := by
  apply mul_left_cancel₀ A_ne
  have h : A*(S+H+X) = X*(1+C p*X)+X*(1+X) := blocks_inv hb
  linear_combination h - A_mul_R

theorem dx_R : dx R = geom 1 ^ 2 + geom p ^ 2 - 1 := by
  rw [R, map_sub, map_add, dx_geom, dx_geom, derivative_X]

theorem A_dx_R : A^2 * dx R = den := by
  have h := geom_mul 1
  rw [map_one, one_mul] at h
  have e := congrArg (· ^ 2) h
  have k := congrArg (· ^ 2) (geom_mul p)
  change ((1+(X:PS))*geom 1)^2 = (1:PS)^2 at e
  change ((1+C p*X)*geom p)^2 = (1:PS)^2 at k
  rw [dx_R, A, den, z, map_add, map_one]
  linear_combination (1+C p*X)^2*e + (1+X)^2*k

theorem d_R (i : Fin 2) : d i R = -X^2*(C (MvPolynomial.pderiv i p)*geom p^2) := by
  rw [R, map_sub, map_add, d_geom, d_geom, d_X, MvPolynomial.pderiv_one, map_zero,
    zero_mul, mul_zero, zero_add, sub_zero]

theorem L_R (i : Fin 2) (q w : Q) (hd : MvPolynomial.pderiv i p = w) (hp : q*w=p) :
    L i q R = -X^2*(geom 1^2 + C w*geom p^2) := by
  have h := geom_mul 1
  rw [map_one, one_mul] at h
  rw [L, M, d_R, hd, dx_R, R]
  have hc : C q * C w = C p := by rw [← map_mul, hp]
  linear_combination X*geom 1*h + X*geom p*geom_mul p + X^2*geom p^2*hc

theorem L_R0 : L 0 u R = -X^2*(geom 1^2 + C v*geom p^2) :=
  L_R _ _ _ (by simp [p,u,v,MvPolynomial.pderiv_X]) rfl

theorem L_R1 : L 1 v R = -X^2*(geom 1^2 + C u*geom p^2) :=
  L_R _ _ _ (by simp [p,u,v,MvPolynomial.pderiv_X]) (mul_comm _ _)
end
end SimpleTwoSided.Formal
