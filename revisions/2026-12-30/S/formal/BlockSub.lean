import BlockCount
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset PowerSeries
variable {n k l : ℕ} {σ : Perm n} {τ : Perm k} {ρ : Perm l}

def root (k : ℕ) (σ : Perm n) := 4 ≤ k ∧ ∃ τ : Perm k, simple τ ∧ Nonempty (Proj σ τ)
def large : Test := fun _ σ => ∃ k, root k σ

theorem root_unique (a : Proj σ τ) (b : Proj σ ρ) (hτ : simple τ) (hρ : simple ρ)
    (hk : 4 ≤ k) (hl : 4 ≤ l) : k = l ∧ ∀ x, (a.f x).val = (b.f x).val :=
  a.unique b (fun x y =>
    ⟨b.fiber_le a hρ (by omega) (by omega) x y,a.fiber_le b hτ (by omega) (by omega) x y⟩)

theorem root_shape {ρ : Perm k} (a : Proj σ τ) (b : Proj σ ρ)
    (hτ : simple τ) (hρ : simple ρ) (hk : 4 ≤ k) : τ = ρ :=
  a.unique_perm b (funext fun x => Fin.ext ((root_unique a b hτ hρ hk hk).2 x))

theorem root_size (h : root k σ) : k ≤ n := by
  obtain ⟨_,_,_,⟨a⟩⟩ := h
  exact a.le

theorem root_order (a : root k σ) (b : root l σ) : k = l := by
  obtain ⟨hk,τ,ht,⟨a⟩⟩ := a
  obtain ⟨hl,ρ,hr,⟨b⟩⟩ := b
  exact (root_unique a b ht hr hk hl).1

theorem enumQ_eq (k : ℕ) :
    enumQ k = ∑ τ : Perm k, if simple τ then wt τ else 0 := by
  rw [enumQ,enumerator,map_sum]
  apply sum_congr rfl
  intro τ _
  by_cases h : simple τ
  · simp [h,liftP,wt,s,t,u,v]
  · simp [h]

theorem count_roots (n k : ℕ) :
    small k * coeff n (F^k) = ∑ σ : Perm n, if root k σ then wt σ else 0 := by
  by_cases hk : 4 ≤ k
  · rw [small,if_pos hk,enumQ_eq,sum_mul]
    trans ∑ τ : Perm k, ∑ σ : Perm n,
      if simple τ ∧ Nonempty (Proj σ τ) then wt σ else 0
    · apply sum_congr rfl
      intro τ _
      by_cases h : simple τ
      · rw [if_pos h,count_simple h (by omega)]
        simp only [h,true_and]
      · simp [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro σ _
    rw [sum_event _ (fun τ : Perm k => simple τ ∧ Nonempty (Proj σ τ))
      (fun _ _ e f => root_shape e.2.some f.2.some e.1 f.1 hk)]
    by_cases h : root k σ
    · obtain ⟨τ,e⟩ := h.2
      rw [if_pos ⟨τ,mem_univ _,e⟩,if_pos h]
    · rw [if_neg (fun e => h ⟨hk,e.choose,e.choose_spec.2⟩),if_neg h]
  · simp [small,root,hk]

theorem coeff_SF (n : ℕ) :
    coeff n (subst F S) = ∑ k ∈ range (n+1), small k * coeff n (F^k) := by
  have c : constantCoeff F = 0 := by rw [← coeff_zero_eq_constantCoeff,F,coeff_mk]; simp
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' c)]
  simp only [S,coeff_mk,smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro k h
  change k ∈ range (n+1)
  rw [mem_range]
  by_contra bad
  have lt : n < k := by omega
  have z : coeff n (F^k) = 0 :=
    coeff_of_lt_order _ (lt_of_lt_of_le (by exact_mod_cast lt)
      (le_order_pow_of_constantCoeff_eq_zero k c))
  exact h (by simp [z])

theorem large_substitution : subst F S = series large := by
  apply PowerSeries.ext
  intro n
  rw [coeff_SF,coeff_series]
  simp_rw [count_roots]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_event _ (fun k => root k σ) (fun _ _ => root_order)]
  by_cases h : large n σ
  · obtain ⟨k,hk⟩ := h
    rw [if_pos ⟨k,mem_range.mpr (Nat.lt_succ_of_le (root_size hk)),hk⟩,
        if_pos (show large n σ from ⟨k,hk⟩)]
  · rw [if_neg (fun e => h ⟨e.choose,e.choose_spec.2⟩),if_neg h]
end
end SimpleTwoSided.Blocks
