import BridgeMap

namespace SimpleTwoSided.Bridge
noncomputable section
open scoped Classical

def ratExpansion (k : ℕ) (f : ℕ → ℕ → ℚ) : Q :=
  ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (k+1),
    if 2*a+b ≤ k then MvPolynomial.C (f a b) * liftP (basis (k+1) a b) else 0

theorem cone {k : ℕ} {A : Q} (h : Pos k A) :
    ∃ f : ℕ → ℕ → ℚ, (∀ a b, 0 ≤ f a b) ∧ A = ratExpansion k f := by
  induction h with
  | zero k => exact ⟨fun _ _ => 0, fun _ _ => le_rfl, by simp [ratExpansion]⟩
  | @add k a b _ _ ia ib =>
    obtain ⟨f,hf,rfl⟩ := ia
    obtain ⟨g,hg,rfl⟩ := ib
    refine ⟨fun i j => f i j + g i j, fun i j => add_nonneg (hf i j) (hg i j), ?_⟩
    simp only [ratExpansion, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : 2*i+j ≤ k <;> simp [hij,add_mul]
  | term i j l r hr =>
    refine ⟨fun a b => if a=i ∧ b=j then r else 0, ?_, ?_⟩
    · intro a b
      dsimp only
      split <;> first | exact hr | exact le_rfl
    · unfold ratExpansion
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single j]
        · rw [if_pos (show 2*i+j ≤ 2*i+j+l by omega),
            lift_basis, show 2*i+j+l+1-1-2*i-j = l by omega]
          simp
        · intro b _ hb
          simp [hb]
        · intro hj
          exact False.elim (hj (Finset.mem_range.mpr (by omega)))
      · intro a _ ha
        simp [ha]
      · intro hi
        exact False.elim (hi (Finset.mem_range.mpr (by omega)))

end
end SimpleTwoSided.Bridge
