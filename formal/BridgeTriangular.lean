import BridgeCone
import BridgeProbe

namespace SimpleTwoSided.Bridge
noncomputable section

def entryQ (k i j : ℕ) (f : ℕ → ℕ → ℚ) (a b : ℕ) : ℚ :=
  if 2*a+b ≤ k then f a b * Basis.probe i j (basis (k+1) a b) else 0

theorem probeQ_expansion (k i j : ℕ) (f : ℕ → ℕ → ℚ) :
    probeQ i j (ratExpansion k f) =
    ∑ a ∈ Finset.range (k+1), ∑ b ∈ Finset.range (k+1), entryQ k i j f a b := by
  unfold ratExpansion
  rw [probeQ_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probeQ_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hv : 2*a+b ≤ k
  · simp only [entryQ,if_pos hv,probeQ_scale]
  · simp [entryQ,hv,probeQ]

theorem probeQ_row (k i j : ℕ) (f : ℕ → ℕ → ℚ) (h : 2*i+j ≤ k) :
    (∑ b ∈ Finset.range (k+1), entryQ k i j f i b) = f i j := by
  rw [Finset.sum_eq_single j]
  · simp [entryQ,h,Basis.pivot]
  · intro b _ hb
    simp [entryQ,Basis.pivot,Ne.symm hb]
  · intro hj
    exact False.elim (hj (Finset.mem_range.mpr (by omega)))

theorem sum_nat (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ a ∈ s, ∃ d : ℕ, f a = d) : ∃ d : ℕ, ∑ a ∈ s, f a = d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨d,hd⟩ := h a (Finset.mem_insert_self _ _)
    obtain ⟨e,he⟩ := ih (fun b hb => h b (Finset.mem_insert_of_mem hb))
    exact ⟨d+e, by rw [Finset.sum_insert ha,hd,he,Nat.cast_add]⟩

/-- The pivot at (i,i+j) has coefficient one, all higher rows have coefficient
    zero and all earlier rows have already been recovered over the naturals. -/
theorem triangular {k : ℕ} {A : P} {f : ℕ → ℕ → ℚ} (hf : ∀ a b, 0 ≤ f a b)
    (hA : liftP A = ratExpansion k f) :
    ∀ i j, 2*i+j ≤ k → ∃ d : ℕ, f i j = d := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j hij
    have hi : i ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
    have h := congrArg (probeQ i j) hA
    rw [probeQ_lift,probeQ_expansion,← Finset.add_sum_erase _ _ hi,
      probeQ_row _ _ _ _ hij] at h
    have tail : ∃ d : ℕ, (∑ a ∈ (Finset.range (k+1)).erase i,
        ∑ b ∈ Finset.range (k+1), entryQ k i j f a b) = d := by
      apply sum_nat
      intro a ha
      apply sum_nat
      intro b _
      rcases Nat.lt_or_gt_of_ne (Finset.mem_erase.mp ha).1 with lt|lt
      · by_cases hv : 2*a+b ≤ k
        · obtain ⟨d,hd⟩ := ih a lt b hv
          exact ⟨d * Basis.probe i j (basis (k+1) a b), by simp [entryQ,hv,hd]⟩
        · exact ⟨0, by simp [entryQ,hv]⟩
      · exact ⟨0, by simp [entryQ,Basis.above _ _ _ _ _ lt]⟩
    obtain ⟨d,hd⟩ := tail
    rw [hd] at h
    have hdle : d ≤ Basis.probe i j A := by
      apply (Nat.cast_le (α := ℚ)).mp
      rw [h]
      exact le_add_of_nonneg_left (hf i j)
    exact ⟨Basis.probe i j A - d, by rw [Nat.cast_sub hdle,h,add_sub_cancel_right]⟩

end
end SimpleTwoSided.Bridge
