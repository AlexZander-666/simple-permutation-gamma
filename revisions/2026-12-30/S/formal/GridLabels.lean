import GridSort

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical
open Equiv Finset

variable {n a : ℕ}

def cuts (σ : Perm (Fin n)) : Finset (Fin n) :=
  univ.filter fun r : Fin n => ∃ q : Fin n, q.val = r.val + 1 ∧ σ q < σ r

def before (σ : Perm (Fin n)) (i : Fin n) := ((cuts σ).filter (· < i)).card

theorem before_le (σ : Perm (Fin n)) (i : Fin n) : before σ i ≤ desc σ :=
  card_le_card (filter_subset _ _)

theorem before_zero (σ : Perm (Fin (n+1))) : before σ 0 = 0 := by
  simp [before]

theorem before_last (σ : Perm (Fin (n+1))) : before σ (Fin.last n) = desc σ := by
  have h : (cuts σ).filter (· < Fin.last n) = cuts σ := by
    refine filter_true_of_mem ?_
    intro i hi
    obtain ⟨_, j, hj, _⟩ := mem_filter.mp hi
    have := Fin.val_last n
    omega
  exact congrArg Finset.card h

theorem before_succ (σ : Perm (Fin (n+1))) (i : Fin n) :
    before σ i.succ =
    before σ i.castSucc + if σ i.succ < σ i.castSucc then 1 else 0 := by
  have hmem : i.castSucc ∈ cuts σ ↔ σ i.succ < σ i.castSucc := by
    simp only [cuts, mem_filter, mem_univ, true_and]
    refine ⟨?_, fun h => ⟨i.succ, rfl, h⟩⟩
    rintro ⟨j, hj, h⟩
    have : j = i.succ := Fin.ext hj
    exact this ▸ h
  unfold before
  have hs : i.succ.val = i.castSucc.val + 1 := rfl
  split
  next h =>
    have he : (cuts σ).filter (· < i.succ) =
        insert i.castSucc ((cuts σ).filter (· < i.castSucc)) := by
      ext k
      simp only [mem_filter, mem_insert]
      have h' := hmem.mpr h
      by_cases hk : k = i.castSucc
      · subst k
        simp [h']
      · rw [or_iff_right hk]
        exact and_congr_right fun _ => by omega
    rw [he, card_insert_of_notMem (by simp)]
  next h =>
    have he : (cuts σ).filter (· < i.succ) = (cuts σ).filter (· < i.castSucc) := by
      ext k
      simp only [mem_filter]
      apply and_congr_right
      intro hk
      have : k ≠ i.castSucc := by rintro rfl; exact h (hmem.mp hk)
      omega
    rw [he, add_zero]

theorem good_strict (σ : Perm (Fin n)) (f : Fin n → Fin a) :
    Good σ f ↔ StrictMono (fun i => toLex (f i, σ i)) := by
  constructor
  · intro h i j hij
    apply Prod.Lex.toLex_lt_toLex.mpr
    rcases (h.1 hij.le).eq_or_lt with he | hl
    · exact .inr ⟨he, h.2 i j hij he⟩
    exact .inl hl
  · intro h
    refine ⟨fun i j hij => (Prod.Lex.toLex_le_toLex'.mp (h.monotone hij)).1, ?_⟩
    intro i j hij he
    exact ((Prod.Lex.toLex_lt_toLex.mp (h hij)).resolve_left he.not_lt).2

theorem good_shift (σ : Perm (Fin n)) (f : Fin n → Fin a) :
    Good σ f ↔ Monotone (fun i => ((f i).val : ℤ) - before σ i) := by
  rw [good_strict]
  cases n with
  | zero => exact ⟨fun _ i => i.elim0, fun _ i => i.elim0⟩
  | succ n =>
    rw [Fin.strictMono_iff_lt_succ, Fin.monotone_iff_le_succ]
    apply forall_congr'
    intro i
    rw [Prod.Lex.toLex_lt_toLex, before_succ]
    have hne := σ.injective.ne (show i.castSucc < i.succ from Fin.castSucc_lt_succ).ne
    dsimp only
    split <;> omega

theorem admissible (σ : Perm (Fin n)) (f : Labels σ a) (i : Fin n) :
    before σ i ≤ (f.val i).val ∧ (f.val i).val - before σ i < a - desc σ := by
  have h := (good_shift σ f.val).mp f.property
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hlo := h (Fin.zero_le i)
    have hhi := h (Fin.le_last i)
    simp only [before_zero, before_last] at hlo hhi
    omega

def labelEquiv (σ : Perm (Fin n)) (a : ℕ) : Labels σ a ≃ Weak n (Fin (a - desc σ)) where
  toFun f := ⟨fun i => ⟨(f.val i).val - before σ i, (admissible σ f i).2⟩, by
    intro i j hij
    have h := (good_shift σ f.val).mp f.property hij
    dsimp only at h
    simp only [Fin.mk_le_mk]
    omega⟩
  invFun g := ⟨fun i => ⟨(g.val i).val + before σ i, by
    have := before_le σ i
    have := (g.val i).isLt
    omega⟩, by
    apply (good_shift σ _).mpr
    intro i j hij
    have h := g.property hij
    dsimp only
    omega⟩
  left_inv f := by
    apply Subtype.ext
    funext i
    exact Fin.ext (Nat.sub_add_cancel (admissible σ f i).1)
  right_inv g := by
    apply Subtype.ext
    funext i
    exact Fin.ext (Nat.add_sub_cancel _ _)

theorem card_labels (σ : Perm (Fin n)) (a : ℕ) :
    Fintype.card (Labels σ a) = Nat.multichoose (a - desc σ) n := by
  rw [Fintype.card_congr (labelEquiv σ a), card_weak, Fintype.card_fin]

theorem grid_count (n a b : ℕ) :
    (∑ σ : Perm (Fin n),
      Nat.multichoose (a - desc σ) n * Nat.multichoose (b - desc σ.symm) n) =
    Nat.multichoose (a*b) n := by
  simpa only [card_labels] using card_grid n a b

end
end SimpleTwoSided.Grid
