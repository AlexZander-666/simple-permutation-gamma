import SeriesBase
import LinearDef

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

theorem desc_id (m : ℕ) : desc (Equiv.refl (Fin m)) = 0 := by
  simp only [desc, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
    Equiv.refl_apply, not_exists, not_and, forall_const, Fin.lt_def]
  intros
  omega

theorem all_subsingleton (m : ℕ) [Subsingleton (Fin m)] : allQ m = 1 := by
  have hh : (Finset.univ : Finset (Equiv.Perm (Fin m))) = {Equiv.refl _} := by
    ext x
    exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton.mpr (Equiv.ext fun _ => Subsingleton.elim _ _))
  rw [allQ, hh, Finset.sum_singleton, Equiv.refl_symm, desc_id, pow_zero, pow_zero, mul_one]

theorem F_zero : constantCoeff F = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, F, coeff_mk, if_pos rfl]

theorem F_one : coeff 1 F = 1 := by
  rw [F, coeff_mk, if_neg (by decide), all_subsingleton]

def H : PS := substInvOfIsUnit F (F_one.symm ▸ isUnit_one)

theorem H_zero : constantCoeff H = 0 := by simp [H]

theorem FH : comp H_zero F = X := by
  rw [comp_apply]
  exact subst_substInvOfIsUnit_right F F_zero _

theorem HF : comp F_zero H = X := by
  rw [comp_apply]
  exact subst_substInvOfIsUnit_left F F_zero _

theorem blocks_inv (hb : BlockGoal) :
    (1+X)*(1+C p*X)*(S+H+X) = X*(1+C p*X) + X*(1+X) := by
  have hc : comp H_zero (subst F S) = S := by
    rw [comp_apply, subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' F_zero)
      (HasSubst.of_constantCoeff_zero' H_zero), ← comp_apply H_zero, FH]
    exact X_subst _
  have k := congrArg (comp H_zero) (show _ = _ from hb)
  simpa only [map_mul, map_add, comp_C, map_one, FH, comp_X, hc] using k

theorem coeff_G (n : ℕ) : coeff n (1+F) = allQ n := by
  cases n with
  | zero => rw [coeff_zero_eq_constantCoeff_apply, map_add, map_one, F_zero, add_zero, all_subsingleton]
  | succ n => simp [coeff_one, F]

def E (f : PS) : PS := X * dx f

theorem coeff_E (n : ℕ) (f : PS) : coeff n (E f) = coeff n f * (n:Q) := by
  cases n with
  | zero => simp [E]
  | succ n => rw [E, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]

@[simp] theorem d_one (i : Fin 2) : d i 1 = 0 := by
  simpa using (d_C i 1)

def eqrhs (f : PS) : PS :=
  f + C (1+p)*E f + C p*E (E f) +
  C (u*(1-u))*d 0 f + C (v*(1-v))*d 1 f +
  C (p*(1-u))*E (d 0 f) + C (p*(1-v))*E (d 1 f) +
  C (p*D)*d 0 (d 1 f)

theorem series_grid (hg : GridGoal) : dx (1+F) = eqrhs (1+F) := by
  apply PowerSeries.ext
  intro n
  simp only [eqrhs, coeff_derivative, coeff_E, map_add (coeff (R:=Q) n),
    coeff_C_mul, coeff_d, coeff_G]
  rw [← map_add (coeff (R:=Q) n) 1 F, coeff_G]
  have h := hg n
  rw [mul_comm, h]
  simp only [p, du, dv, D]
  ring

theorem grid_pde (hg : GridGoal) :
    dx F = 1+F+(1+2*C p)*X*dx F + C p * X^2 * dx (dx F)
     + C u*(1-C u)*d 0 F + C v*(1-C v)*d 1 F
     + C p*X*((1-C u)*dx (d 0 F)+(1-C v)*dx (d 1 F)) + C p*C D*d 0 (d 1 F) := by
  have h := series_grid hg
  simp only [eqrhs, E, map_add, derivative_one, d_one, dx_mul, derivative_X, zero_add,
    map_mul, map_sub, map_one] at h
  refine h.trans ?_
  ring

end
end SimpleTwoSided.Formal
