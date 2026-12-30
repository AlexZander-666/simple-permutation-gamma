import Common
import RunWord

namespace SimpleTwoSided.Bridge
noncomputable section
open scoped Classical
open RunWord

theorem simple_of_le_two {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : n ≤ 2) :
    simple π := by
  intro a b k hk hkn
  omega

theorem enumerator_one : enumerator 1 = 1 := by
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {Equiv.refl _} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_singleton,Fintype.card_perm,Fintype.card_fin]
    rfl
  rw [enumerator, h, Finset.sum_singleton, if_pos (simple_of_le_two _ (by decide))]
  simp [desc_drops, drops]

theorem enumerator_two : enumerator 2 = 1+s*t := by
  have ne : Equiv.refl (Fin 2) ≠ Equiv.swap 0 1 := by
    intro h
    have a := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
    simp at a
  have h : (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl _, Equiv.swap 0 1} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair ne, Fintype.card_perm, Fintype.card_fin]
    rfl
  have d (π : Equiv.Perm (Fin 2)) : desc π = if π 1 < π 0 then 1 else 0 := by
    rw [desc_drops, show 2-1=0+1 by decide, drops_step,
      show seq π (0+1) = (π 1).val from seq_fin π 1,
      show seq π 0 = (π 0).val from seq_fin π 0]
    simp [drops]
  rw [enumerator, h, Finset.sum_pair ne, if_pos (simple_of_le_two _ (by decide)),
    if_pos (simple_of_le_two _ (by decide))]
  simp [d, Equiv.symm_swap]

theorem not_simple_three (π : Equiv.Perm (Fin 3)) : ¬simple π := by
  intro hs
  have center (x : Fin 3) (hx : x.val ≠ 1) : (π x).val = 1 := by
    by_contra hy
    let a := if x.val = 0 then 1 else 0
    let b := if (π x).val = 0 then 1 else 0
    apply hs a b 2 (by decide) (by decide) (by unfold a; split <;> omega)
      (by unfold b; split <;> omega)
    intro r
    have eq : (π r).val = (π x).val ↔ r.val = x.val :=
      ⟨fun h => congrArg Fin.val (π.injective (Fin.ext h)),
        fun h => congrArg (fun z => (π z).val) (Fin.ext h)⟩
    unfold a b
    split <;> split <;> omega
  have eq : (0 : Fin 3) = 2 := π.injective
    (Fin.ext ((center 0 (by decide)).trans (center 2 (by decide)).symm))
  exact (by decide : (0 : Fin 3) ≠ 2) eq

theorem enumerator_three : enumerator 3 = 0 := by
  exact Finset.sum_eq_zero fun π _ => if_neg (not_simple_three π)

theorem small_cases : LowGoal := by
  intro n hn ht
  rcases show n = 1 ∨ n = 2 ∨ n = 3 by omega with rfl|rfl|rfl
  · refine ⟨fun _ _ => 1, ?_⟩
    simp [enumerator_one, expansion, basis]
  · refine ⟨fun i j => if i=0 ∧ j=0 then 1 else 0, ?_⟩
    simp [enumerator_two, expansion, Finset.sum_range_succ, basis]
  · refine ⟨fun _ _ => 0, ?_⟩
    simp [enumerator_three, expansion]

end
end SimpleTwoSided.Bridge
