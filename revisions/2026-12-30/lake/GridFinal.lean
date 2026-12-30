import GridOp

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical
open MvPolynomial

theorem step_compose (n : ℕ) (f : Q) :
    step n 0 (step n 1 f) + (n:Q)*((1-u)*((1-v)*f)) =
    ((n:Q)+1) * (1+n*p) * f +
    u*(1-u)*(1+n*v)*du f + v*(1-v)*(1+n*u)*dv f +
    p*((1-u)*(1-v))*du (dv f) := by
  have hv : pderiv (0 : Fin 2) (X 1 : Q) = 0 := pderiv_X_of_ne (by decide)
  unfold step p u v du dv
  simp only [map_add, map_sub, Derivation.leibniz, smul_eq_mul, hv,
    Derivation.map_one_eq_zero, Derivation.map_natCast, mul_zero, sub_zero, add_zero]
  ring

theorem main : GridGoal := by
  intro n
  rw [← step_compose]
  apply T_injective (n+2)
  intro a b
  rw [show (n:Q)+1 = ((n+1:ℕ):Q) by simp, T_nat, T_grid, map_add,
    T_step_u, T_step_v, T_grid, T_nat, T_diff_u, T_diff_v, T_grid]
  rw [Nat.cast_add, Nat.cast_one, grid_multiplier n _ (Nat.mul_pos (Nat.succ_pos a) (Nat.succ_pos b))]
  push_cast
  ring

#print axioms main
end
end SimpleTwoSided.Grid
