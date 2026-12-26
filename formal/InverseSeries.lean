import InverseJet
import GridFinal
namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

def B (f : PS) : PS := X * mk fun n => linear n (coeff n f)

@[simp] theorem B_zero (f : PS) : constantCoeff (B f) = 0 := by simp [B]
theorem coeff_B (f : PS) (n : ℕ) : coeff (n+1) (B f) = linear n (coeff n f) := by
  rw [B, coeff_succ_X_mul, coeff_mk]

theorem B_sub (f g : PS) : B (f-g) = B f - B g := by
  apply PowerSeries.ext
  rintro (_|n)
  · simp
  simp only [map_sub, coeff_B, linear, moment, du, dv]
  ring

theorem coeff_L (n : ℕ) (i : Fin 2) (q : Q) (f : PS) :
    coeff n (L i q f) = ((n:Q)-1)*coeff n f + (1-q)*MvPolynomial.pderiv i (coeff n f) := by
  change coeff n (E f + ((1-C q)*d i f-f)) = _
  rw [map_add, coeff_E, map_sub, sub_mul, one_mul, map_sub, coeff_C_mul, coeff_d]
  ring

def T (f : PS) := X * (-f + C p * (L 0 u f + L 1 v f) - C p * E f)

theorem dx_B (f : PS) : dx (B f) = dx (T f) + C D*mom f := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative, coeff_B, mul_comm, linear_scale, map_add, coeff_derivative,
    T, coeff_succ_X_mul, map_sub, map_add, map_neg, coeff_C_mul, map_add,
    coeff_L, coeff_L, coeff_C_mul, coeff_E, coeff_C_mul, mom]
  simp only [map_add, coeff_C_mul, coeff_d, moment, du, dv]
  ring

theorem M_zero (i : Fin 2) (q : Q) : constantCoeff (M i q H) = 0 := by
  have hi : constantCoeff (d i H) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_d, coeff_zero_eq_constantCoeff_apply,
      H_zero, map_zero]
  rw [M, map_sub, map_mul, hi, H_zero, mul_zero, sub_zero]

theorem integrated :
    X = (1+X)*H - B H + T H + C p * (M 0 u H * M 1 v H) * W := by
  apply derivative.ext
  · change dx X = dx _
    rw [map_add, map_add, map_sub, dx_B, derivative_X]
    refine (inverse_pde Grid.main).trans ?_
    ring
  · simp only [T, map_add, map_mul, map_sub, B_zero, constantCoeff_X, H_zero, M_zero]
    ring

theorem inverse_equation :
    (H - X - B H)*dx H + C p*(L 0 u H * L 1 v H) = 0 := by
  have e := integrated
  unfold T E L at e
  unfold L
  linear_combination -(dx H)*e - C p*(M 0 u H*M 1 v H)*Wr

#print axioms inverse_equation
end
end SimpleTwoSided.Formal
