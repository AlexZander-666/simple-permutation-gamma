import BlockCount
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset PowerSeries
variable {n : ℕ} {σ : Perm n} {τ : Perm 2} {d : Fin 2 → ℕ} {r : Patterns d}

def up := one 2
def down : Perm 2 := Equiv.swap 0 1

theorem up_ne_down : up ≠ down := by
  intro eq
  have h := DFunLike.congr_fun eq 0
  simp [up,down,one] at h

theorem binary_cases (τ : Perm 2) : τ = up ∨ τ = down := by
  have ne := τ.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  rcases bin (τ 0) with h | h
  · left
    apply Equiv.ext
    intro i
    rcases bin i with rfl | rfl <;> simp only [up,one,Equiv.refl_apply] <;> omega
  · right
    apply Equiv.ext
    intro i
    rcases bin i with rfl | rfl <;> simp [down] <;> omega

theorem up_weight : wt up = 1 := by
  have h : desc up = 0 := by
    rw [← sum_count,Fin.sum_univ_two]
    have hh (x) : ¬ step up x := by
      rintro ⟨y,he,lt⟩
      change y < x at lt
      omega
    simp [count,hh]
  change u^(desc up) * v^(desc up) = 1
  simp [h]

theorem down_weight : wt down = p := by
  have h : desc down = 1 := by
    rw [← sum_count,Fin.sum_univ_two]
    have h0 : step down 0 := ⟨1,rfl,by simp [down]⟩
    have h1 : ¬ step down 1 := by rintro ⟨y,he,_⟩; omega
    simp [count,h0,h1]
  have hs : down.symm = down := Equiv.symm_swap _ _
  simp [wt,hs,h,p]

def indec (τ : Perm 2) : Test := fun n σ => 0 < n ∧ ¬ splitAt σ τ
def decomp (τ : Perm 2) : Test := fun _ σ => splitAt σ τ
def side (τ : Perm 2) (i : Fin 2) : Test := if i = 0 then indec τ else allT

theorem split_size (h : splitAt σ τ) : 2 ≤ n := by
  obtain ⟨_,c⟩ := h
  obtain ⟨a,_⟩ := c.exists_proj
  exact a.le

theorem side_allowed (a : Diagram σ τ d r) :
    Allowed (side τ) r ↔ ¬ splitAt (r 0) τ := by
  constructor
  · intro h
    exact (show indec τ (d 0) (r 0) from h 0).2
  · intro h i
    rw [side]
    split
    · subst i
      exact ⟨a.pos _,h⟩
    · exact a.pos _

theorem rigid_side (τ : Perm 2) : Rigid τ (side τ) := by
  rintro n σ d d' ⟨r,h,⟨a⟩⟩ ⟨r',h',⟨b⟩⟩
  exact a.lhs.size_eq b.lhs (binary_unique a b ((side_allowed a).mp h) ((side_allowed b).mp h'))

theorem side_assembly (τ : Perm 2) : assembled τ (side τ) = decomp τ := by
  funext n σ
  apply propext
  constructor
  · rintro ⟨d,r,_,⟨a⟩⟩
    exact ⟨_,a.proj.cut⟩
  · intro h
    obtain ⟨d,r,⟨a⟩,hr⟩ := minimal_binary h
    exact ⟨d,r,(side_allowed a).mpr hr,⟨a⟩⟩

theorem binary_product (τ : Perm 2) :
    series (decomp τ) = C (wt τ) * (series (indec τ) * F) := by
  apply PowerSeries.ext
  intro n
  have pos : ∀ i n σ, side τ i n σ → 0 < n := by
    intro i n σ h
    unfold side at h
    split at h
    · exact h.1
    · exact h
  have h := coeff_assembly τ (side τ) pos (rigid_side τ) n
  rw [side_assembly,Fin.prod_univ_two] at h
  rw [coeff_C_mul]
  simpa only [side,if_true,if_neg (show (1 : Fin 2) ≠ 0 by decide),series_all] using h.symm

theorem binary_partition (τ : Perm 2) :
    F = series (indec τ) + series (decomp τ) := by
  apply PowerSeries.ext
  intro n
  rw [← series_all,map_add,coeff_series,coeff_series,coeff_series,← sum_add_distrib]
  apply sum_congr rfl
  intro σ _
  by_cases h : splitAt σ τ
  · have hn : 0 < n := lt_of_lt_of_le (by decide : 0 < 2) (split_size h)
    simp [allT,indec,decomp,h,hn]
  by_cases e : 0 < n <;> simp [allT,indec,decomp,h,e]

theorem binary_recurrence (τ : Perm 2) :
    F = series (indec τ) * (1 + C (wt τ) * F) := by
  calc
    F = series (indec τ) + series (decomp τ) := binary_partition τ
    _ = _ := by rw [binary_product,mul_add,mul_one,mul_left_comm]

end
end SimpleTwoSided.Blocks
