import Common
import Kernel
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

abbrev dx := derivative Q

def d (i : Fin 2) : PS →+ PS where
  toFun f := mk fun n => MvPolynomial.pderiv i (coeff n f)
  map_zero' := PowerSeries.ext fun n => by simp
  map_add' f g := PowerSeries.ext fun n => by simp

@[simp] theorem coeff_d (i : Fin 2) (f : PS) (n : ℕ) :
    coeff n (d i f) = MvPolynomial.pderiv i (coeff n f) :=
  coeff_mk n (fun k => MvPolynomial.pderiv i (coeff k f))

@[simp] theorem d_C (i : Fin 2) (a : Q) : d i (C a) = C (MvPolynomial.pderiv i a) :=
  PowerSeries.ext fun n => by by_cases hn : n=0 <;> simp [coeff_C, hn]

@[simp] theorem d_rational (i : Fin 2) (a : ℚ) : d i (C (MvPolynomial.C a)) = 0 := by
  simp

@[simp] theorem d_X (i : Fin 2) : d i X = 0 :=
  PowerSeries.ext fun n => by simp [coeff_X, apply_ite]

theorem d_mul (i : Fin 2) (f g : PS) : d i (f * g) = d i f * g + f * d i g :=
  PowerSeries.ext fun n => by
    simp only [coeff_d, coeff_mul, map_sum, MvPolynomial.pderiv_mul, map_add, Finset.sum_add_distrib]

theorem d_dx (i : Fin 2) (f : PS) : d i (dx f) = dx (d i f) :=
  PowerSeries.ext fun n => by
    simp [dx, coeff_derivative, mul_comm]

theorem dx_mul (f g : PS) : dx (f*g) = dx f*g + f*dx g := by
  simpa only [smul_eq_mul, mul_comm, add_comm] using (dx.leibniz f g)

variable {g : PS}
def comp (h : constantCoeff g = 0) : PS →ₐ[Q] PS :=
  substAlgHom (HasSubst.of_constantCoeff_zero' h)

theorem comp_apply (h : constantCoeff g = 0) (f : PS) :
    comp h f = subst g f := congrFun (coe_substAlgHom (HasSubst.of_constantCoeff_zero' h)) f

@[simp] theorem comp_X (h : constantCoeff g = 0) : comp h X = g :=
  by rw [comp_apply, subst_X (HasSubst.of_constantCoeff_zero' h)]

@[simp] theorem comp_C (h : constantCoeff g = 0) (a : Q) : comp h (C a) = C a :=
  (comp h).commutes a

theorem dx_comp (h : constantCoeff g = 0) (f : PS) : dx (comp h f) = comp h (dx f) * dx g :=
  by rw [comp_apply, comp_apply]; exact derivative_subst (f := f) (g := g) (HasSubst.of_constantCoeff_zero' h)


def err (i : Fin 2) (h : constantCoeff g = 0) (f : PS) : PS :=
  d i (comp h f) - comp h (d i f) - comp h (dx f) * d i g

theorem err_shift (i : Fin 2) (h : constantCoeff g = 0) (f : PS) (a : Q) :
    err i h (X * f + C a) = g * err i h f := by
  simp only [err, map_add, map_mul, comp_X, comp_C, d_mul, d_X, d_C,
    dx_mul, derivative_X, derivative_C, map_one, map_zero]
  ring

theorem d_comp (i : Fin 2) (h : constantCoeff g = 0) (f : PS) :
    d i (comp h f) = comp h (d i f) + comp h (dx f) * d i g := by
  suffices hz : err i h f = 0 from sub_eq_iff_eq_add'.mp (sub_eq_zero.mp hz)
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    rw [eq_X_mul_shift_add_const f, err_shift, coeff_mul]
    apply Finset.sum_eq_zero
    intro ab ha
    obtain ⟨a,b⟩ := ab
    change coeff a g * coeff b _ = 0
    have hab : a + b = n := Finset.mem_antidiagonal.mp ha
    by_cases hx : a = 0
    · rw [hx, coeff_zero_eq_constantCoeff_apply, h, zero_mul]
    · rw [ih b (by omega),mul_zero]

end
end SimpleTwoSided.Formal
