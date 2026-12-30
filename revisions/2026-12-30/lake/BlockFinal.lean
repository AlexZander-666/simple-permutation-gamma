import BlockBinary
import BlockSub
import Mathlib.Tactic.Ring
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset PowerSeries
variable {n : ℕ} {σ : Perm n}

def singleT : Test := fun n _ => n = 1

theorem one_weight (σ : Perm 1) : wt σ = 1 := by
  have h (τ : Perm 1) : desc τ = 0 := by
    have hh (x) : ¬ step τ x := by
      rintro ⟨y,e,_⟩
      omega
    rw [← sum_count]
    simp [count,hh]
  simp [wt,h]

theorem series_single : series singleT = X := by
  apply PowerSeries.ext
  intro n
  rw [coeff_series,coeff_X]
  by_cases h : n = 1
  · subst n
    simp [singleT,one_weight]
  simp [singleT,h]

theorem alternatives (σ : Perm n) (hn : 2 ≤ n) :
    splitAt σ up ∨ splitAt σ down ∨ large n σ := by
  obtain ⟨k,hk,τ,hs,⟨a⟩⟩ := exists_simple σ hn
  by_cases h : k = 2
  · subst k
    rcases binary_cases τ with rfl | rfl
    · exact Or.inl ⟨_,a.cut⟩
    · exact Or.inr (Or.inl ⟨_,a.cut⟩)
  exact Or.inr (Or.inr ⟨k,simple_ne_three hs (by omega),τ,hs,⟨a⟩⟩)

theorem disjoint_binary (hu : splitAt σ up) (hd : splitAt σ down) : False := by
  obtain ⟨_,a⟩ := hu
  obtain ⟨_,b⟩ := hd
  exact up_ne_down (a.same b)

theorem disjoint_large (h : large n σ) (τ : Perm 2) : ¬ splitAt σ τ := by
  obtain ⟨_,hk,_,hs,⟨a⟩⟩ := h
  exact large_not_binary a hs (by omega)

theorem partition_term (σ : Perm n) :
    (if allT n σ then wt σ else 0) =
      (if singleT n σ then wt σ else 0) + (if decomp up n σ then wt σ else 0) +
      (if decomp down n σ then wt σ else 0) + (if large n σ then wt σ else 0) := by
  by_cases hn : 2 ≤ n
  · have pos : 0 < n := by omega
    have ne : n ≠ 1 := by omega
    rcases alternatives σ hn with hu | hd | hl
    · have nd : ¬ splitAt σ down := disjoint_binary hu
      have nl : ¬ large n σ := fun h => disjoint_large h _ hu
      simp [allT,pos,singleT,ne,decomp,hu,nd,nl]
    · have nu : ¬ splitAt σ up := fun h => disjoint_binary h hd
      have nl : ¬ large n σ := fun h => disjoint_large h _ hd
      simp [allT,pos,singleT,ne,decomp,hd,nu,nl]
    · simp [allT,pos,singleT,ne,decomp,hl,disjoint_large hl]
  · have b (τ) : ¬ splitAt σ τ := fun h => hn (split_size h)
    have nl : ¬ large n σ := by
      rintro ⟨k,hk⟩
      exact hn (le_trans (le_trans (by decide : 2 ≤ 4) hk.1) (root_size hk))
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl <;>
      simp [allT,singleT,decomp,b,nl]

theorem partition_all :
    F = X + series (decomp up) + series (decomp down) + subst F S := by
  rw [large_substitution,← series_all,← series_single]
  apply PowerSeries.ext
  intro n
  simp only [map_add,coeff_series,← sum_add_distrib]
  exact sum_congr rfl fun σ _ => partition_term σ

theorem eliminated :
    subst F S + X + F = series (indec up) + series (indec down) := by
  have h :
      subst F S + X + F + (series (decomp up) + series (decomp down)) =
      series (indec up) + series (indec down) + (series (decomp up) + series (decomp down)) := by
    calc
      _ = F + (X + series (decomp up) + series (decomp down) + subst F S) := by ac_rfl
      _ = F + F := by rw [← partition_all]
      _ = (series (indec up) + series (decomp up)) +
          (series (indec down) + series (decomp down)) :=
        congrArg₂ (· + ·) (binary_partition up) (binary_partition down)
      _ = _ := by ac_rfl
  exact add_right_cancel h

/-- The denominator-cleared inverse identity specialized at the original series. -/
theorem main : BlockGoal := by
  have ueq := binary_recurrence up
  have deq := binary_recurrence down
  rw [up_weight,map_one,one_mul] at ueq
  rw [down_weight] at deq
  unfold BlockGoal
  rw [eliminated]
  calc
    _ = (series (indec up)*(1+F))*(1+C p*F) +
        (series (indec down)*(1+C p*F))*(1+F) := by ring
    _ = _ := by rw [← ueq,← deq]

#print axioms main
end
end SimpleTwoSided.Blocks
