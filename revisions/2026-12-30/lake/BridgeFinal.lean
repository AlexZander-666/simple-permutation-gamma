import BridgeNat
import BridgeLow
import BridgeTriangular

namespace SimpleTwoSided.Bridge
noncomputable section
open scoped Classical

theorem support : SupportGoal := by
  intro n g hn he i j hij hg
  simpa only [Nat.add_right_comm i j 1, Nat.add_right_comm i (n-1-2*i-j) 1]
    using support_nat hn he hij hg

theorem integral : IntegralGoal := by
  intro n hn h
  cases n with
  | zero => omega
  | succ k =>
    change Pos k (liftP (enumerator (k+1))) at h
    obtain ⟨f,hf,he⟩ := cone h
    have hnat : ∀ i j, ∃ d : ℕ, 2*i+j ≤ k → f i j = d := by
      intro i j
      by_cases hij : 2*i+j ≤ k
      · obtain ⟨d,hd⟩ := triangular hf he i j hij
        exact ⟨d,fun _ => hd⟩
      · exact ⟨0,fun h' => (hij h').elim⟩
    let g := fun i j => Classical.choose (hnat i j)
    refine ⟨g, lift_injective ?_⟩
    rw [he,ratExpansion,lift_expansion]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : 2*i+j ≤ k
    · have hg : f i j = (g i j : ℚ) := Classical.choose_spec (hnat i j) hij
      simp only [Nat.add_sub_cancel, if_pos hij, hg, map_natCast, lift_basis]
    · simp [hij]

end
end SimpleTwoSided.Bridge
