import RationalPart
namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

theorem linear_add (m : ℕ) (a b : Q) :
    linear m (a+b) = linear m a + linear m b := by
  simp only [linear, moment, du, dv, map_add]
  ring

theorem linear_const (m k : ℕ) :
    linear m ((-1:Q)^k) = (((m:Q)-2)*p-1)*(-1:Q)^k := by
  have e (i : Fin 2) : MvPolynomial.pderiv i ((-1:Q)^k) = 0 := by
    rw [MvPolynomial.pderiv_pow, map_neg, MvPolynomial.pderiv_one, neg_zero, mul_zero]
  simp only [linear, moment, du, dv, e, map_zero, mul_zero, add_zero]

theorem along (i : Fin 2) (q : Q) (hp : q * MvPolynomial.pderiv i p = p) (m : ℕ) :
    q * MvPolynomial.pderiv i ((-p)^m) = (m:Q)*(-p)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, MvPolynomial.pderiv_mul, map_neg, Nat.cast_succ]
    linear_combination (-p)*ih - (-p)^m*hp

theorem along_mixed (m : ℕ) (f : Q) (hu : u*du f = (m:Q)*f) (hv : v*dv f = (m:Q)*f) :
    p*du (dv f) = (m:Q)^2*f := by
  have he := congrArg (MvPolynomial.pderiv 0) hv
  have hv' : MvPolynomial.pderiv 0 v = 0 := by simp [v, MvPolynomial.pderiv_X]
  rw [MvPolynomial.pderiv_mul, hv', zero_mul, zero_add, MvPolynomial.pderiv_mul,
    Derivation.map_natCast, zero_mul, zero_add] at he
  unfold du at hu
  rw [p, du, mul_assoc, he]
  linear_combination (m:Q)*hu

theorem linear_negp (m : ℕ) :
    linear (m+1) ((-p)^m) = ((m:Q)-1-p)*(-p)^m := by
  let f := (-p)^m
  have h1 : u*du f = (m:Q)*f := along 0 u (by simp [p,u,v,MvPolynomial.pderiv_X]) m
  have h2 : v*dv f = (m:Q)*f := along 1 v (by simp [p,u,v,MvPolynomial.pderiv_X,mul_comm]) m
  have hm : moment f = (m:Q)*f+(m:Q)*f+(m:Q)^2*f := by
    rw [moment,h1,h2,along_mixed m f h1 h2]
  have hg : p*((1-u)*du f+(1-v)*dv f) =
      (v*(1-u)+u*(1-v)) * ((m:Q)*f) := by
    rw [p]
    linear_combination v*(1-u)*h1 + u*(1-v)*h2
  have hne : ((↑(m+1:ℕ):Q)+1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (by omega)
  apply mul_left_cancel₀ hne
  change _ * linear (m+1) f = _*(_*f)
  rw [linear_scale, hm, hg, D, p, Nat.cast_succ]
  ring

theorem R_coeff (k : ℕ) : coeff (k+1+1) R = (-1:Q)^(k+1) + (-p)^(k+1) := by
  rw [R, map_sub, map_add, coeff_succ_X_mul, coeff_succ_X_mul, geom, geom, coeff_mk, coeff_mk,
    coeff_X, if_neg (by omega), sub_zero]

theorem R_first : coeff 1 R = 1 := by
  rw [R, map_sub, map_add, coeff_succ_X_mul, coeff_succ_X_mul, geom, geom, coeff_mk, coeff_mk,
    coeff_one_X, pow_zero, pow_zero, add_sub_cancel_right]

theorem R_tail (k : ℕ) :
    coeff (k+3) (R-X-B R) =
    -((k:Q))*(p*(-1:Q)^(k+1) + (-p)^(k+1)) := by
  rw [map_sub, map_sub, coeff_B, R_coeff, R_coeff, coeff_X, if_neg (by omega), sub_zero,
    linear_add, linear_const, linear_negp, Nat.cast_succ, Nat.cast_succ, pow_succ (-1:Q) (k+1),
    pow_succ (-p) (k+1)]
  ring

theorem correction : R-X-B R = X^4 * (-C p * (geom 1^2 + C p*geom p^2)) := by
  apply PowerSeries.ext
  rintro (_|_|_|_|k)
  · simp [R]
  · rw [map_sub, map_sub, coeff_B, R_first, coeff_one_X, sub_self, coeff_zero_eq_constantCoeff_apply,
      coeff_X_pow_mul', if_neg (by decide)]
    simp [R, linear, moment, du, dv]
  · rw [map_sub, map_sub, coeff_B, R_first, R_coeff, coeff_X, if_neg (by decide),
      coeff_X_pow_mul', if_neg (by decide)]
    simp [linear, moment, du, dv]
    ring
  · rw [R_tail, coeff_X_pow_mul', if_neg (by decide), Nat.cast_zero, neg_zero, zero_mul]
  · rw [R_tail, coeff_X_pow_mul _ 4 k, neg_mul (C p), map_neg, coeff_C_mul, map_add, coeff_C_mul,
      coeff_geom_sq, coeff_geom_sq, Nat.cast_succ, pow_succ (-1:Q) (k+1), pow_succ (-1:Q) k,
      pow_succ (-p) (k+1), pow_succ (-p) k]
    ring
end
end SimpleTwoSided.Formal
