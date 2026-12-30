import GridWeight

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical
open MvPolynomial

/-- Separable linear weight on the two exponents. -/
def T (l r : ℕ → ℚ) : Q →ₗ[ℚ] ℚ :=
  Finsupp.lsum ℚ (fun m : Fin 2 →₀ ℕ =>
    (LinearMap.ringLmapEquivSelf ℚ ℚ ℚ).symm (l (m 0) * r (m 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

theorem T_mono (l r : ℕ → ℚ) (m : Fin 2 →₀ ℕ) (c : ℚ) :
    T l r (monomial m c) = c * (l (m 0) * r (m 1)) :=
  sum_monomial_eq <| map_zero _

theorem T_pow (l r : ℕ → ℚ) (i j : ℕ) :
    T l r (u^i * v^j) = l i * r j := by
  rw [u, v, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, T_mono]
  simp

theorem T_grid (n a b : ℕ) :
    T (w (n+1) a) (w (n+1) b) (allQ n) =
      (Nat.multichoose ((a+1)*(b+1)) n : ℚ) := by
  rw [allQ, map_sum, ← grid_count, Nat.cast_sum]
  refine Finset.sum_congr rfl ?_
  intro σ _
  have hb : ∀ τ : Equiv.Perm (Fin n), desc τ ≤ n := by
    intro τ
    simpa [desc] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i => ∃ j : Fin n, j.val = i.val+1 ∧ τ j < τ i)
  rw [T_pow, w_labels _ _ _ (hb σ), w_labels _ _ _ (hb σ.symm), Nat.cast_mul]

theorem T_delta (f : Q) (m : Fin 2 →₀ ℕ) :
    T (w 0 (m 0)) (w 0 (m 1)) f = coeff m f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, hp, hq, coeff_add]
  | monomial e c =>
    rw [T_mono, coeff_monomial, w_zero, w_zero]
    by_cases h : e = m
    · simp [h]
    rw [if_neg h]
    by_cases h0 : e 0 = m 0
    · have h1 : e 1 ≠ m 1 := by
        intro h1
        apply h
        ext i
        fin_cases i
        · exact h0
        · exact h1
      simp [h1]
    · simp [h0]

theorem T_sub_left (l s r : ℕ → ℚ) (f : Q) :
    T (l-s) r f = T l r f - T s r f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial e c => simp only [T_mono, Pi.sub_apply]; ring

theorem T_sub_right (l s r : ℕ → ℚ) (f : Q) :
    T l (s-r) f = T l s f - T l r f := by
  induction f using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | monomial e c => simp only [T_mono, Pi.sub_apply]; ring

/-- Successive differences strip one denominator, including its constant term. -/
theorem recover (H : (ℕ → ℚ) → ℚ) (hs : ∀ l r, H (l-r) = H l - H r)
    (k : ℕ) (hz : ∀ a, H (w k a) = 0) : ∀ a, H (w 0 a) = 0 := by
  induction k with
  | zero => exact hz
  | succ k ih =>
    apply ih
    intro a
    cases a with
    | zero =>
      have he : w k 0 = w (k+1) 0 := by
        funext d
        rw [w_succ k, w_tail, add_zero]
      rw [he, hz]
    | succ a =>
      have he : w k (a+1) = w (k+1) (a+1) - w (k+1) a := by
        funext d
        rw [Pi.sub_apply, w_succ k (a+1) d, w_pred, add_sub_cancel_right]
      rw [he, hs, hz, hz, sub_self]

theorem T_injective (k : ℕ) (f g : Q)
    (h : ∀ a b, T (w k a) (w k b) f = T (w k a) (w k b) g) : f = g := by
  apply sub_eq_zero.mp
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero, ← T_delta]
  apply recover (fun l => T l (w 0 (m 1)) (f-g)) (fun l r => T_sub_left l r _ _) k
  intro a
  apply recover (fun r => T (w k a) r (f-g)) (fun l r => T_sub_right _ l r _) k
  intro b
  rw [map_sub, h, sub_self]

end
end SimpleTwoSided.Grid
