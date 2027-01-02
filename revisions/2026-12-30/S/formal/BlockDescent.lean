import BlockLayout
import Common
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset
variable {n k : ℕ} {σ : Perm n} {α β τ : Perm k} {d : Fin k → ℕ} {r : Patterns d}

def step (σ : Perm n) (x : Fin n) : Prop :=
  ∃ y, y.val = x.val+1 ∧ σ y < σ x

def count (σ : Perm n) (x : Fin n) : ℕ := if step σ x then 1 else 0

theorem sum_count (σ : Perm n) : ∑ x, count σ x = desc σ := by
  trans (univ.filter (step σ)).card
  · exact sum_boole (R := ℕ) (step σ) univ
  unfold desc
  congr 1
  ext x
  simp [step]

theorem next_iff (x y : Fin n) :
    y.val = x.val+1 ↔ x < y ∧ ∀ z, x < z → z < y → False := by
  constructor
  · exact fun h => ⟨by omega, fun z hx hy => by omega⟩
  · rintro ⟨h,f⟩
    by_contra ne
    exact f ⟨x.val+1,by omega⟩ (by simp only [Fin.lt_def]; omega)
      (by simp only [Fin.lt_def]; omega)

namespace Layout

theorem inside_next (L : Layout n α d) (i) (x y : Fin (d i)) (e : y.val = x.val+1) :
    (L.put i y).val = (L.put i x).val + 1 := by
  apply (next_iff _ _).mpr
  refine ⟨L.inc i (by omega),?_⟩
  intro z hx hy
  obtain ⟨j,w,rfl⟩ := L.cov z
  have le := L.mono hx.le
  have ge := L.mono hy.le
  rw [rank_put,rank_put] at le ge
  obtain rfl := α.injective (le_antisymm le ge)
  exact ((next_iff x y).mp e).2 w ((L.inc i).lt_iff_lt.mp hx) ((L.inc i).lt_iff_lt.mp hy)

theorem last_le (L : Layout n α d) (i) (x : Fin (d i)) (e : x.val+1 = d i)
    (j) (y : Fin (d j)) (h : L.put i x < L.put j y) : α i < α j := by
  have le := L.mono h.le
  rw [rank_put,rank_put] at le
  apply lt_of_le_of_ne le
  intro eq
  obtain rfl := α.injective eq
  have := (L.inc i).lt_iff_lt.mp h
  omega

theorem outside_next (L : Layout n α d) (i) (x : Fin (d i)) (e : x.val+1 = d i)
    (j) (y : Fin (d j)) (h : (α j).val = (α i).val+1) (hy : y.val = 0) :
    (L.put j y).val = (L.put i x).val+1 := by
  apply (next_iff _ _).mpr
  refine ⟨L.sep (by omega : α i < α j) _ _,?_⟩
  intro z hx hz
  obtain ⟨l,w,rfl⟩ := L.cov z
  have ll := L.last_le i x e l w hx
  have le := L.mono hz.le
  rw [rank_put,rank_put] at le
  obtain rfl := α.injective (show α l = α j by omega)
  have := (L.inc _).lt_iff_lt.mp hz
  omega

theorem next_rank (L : Layout n α d) (pos : ∀ i, 0 < d i)
    (i) (x : Fin (d i)) (e : x.val+1 = d i)
    (j) (y : Fin (d j)) (h : (L.put j y).val = (L.put i x).val+1) :
    (α j).val = (α i).val+1 := by
  have H := (next_iff _ _).mp h
  apply (next_iff _ _).mpr
  refine ⟨L.last_le i x e j y H.1, ?_⟩
  intro z hx hy
  obtain ⟨l,rfl⟩ := α.surjective z
  exact H.2 (L.put l ⟨0,pos l⟩) (L.sep hx _ _) (L.sep hy _ _)

theorem compare (L : Layout n α d) {i j} (ne : i ≠ j) (x : Fin (d i)) (y : Fin (d j)) :
    L.put i x < L.put j y ↔ α i < α j := by
  refine ⟨fun lt => ?_,fun h => L.sep h _ _⟩
  have le := L.mono lt.le
  rw [rank_put,rank_put] at le
  exact lt_of_le_of_ne le (α.injective.ne ne)

end Layout

theorem count_inside (L : Layout n α d) (R : Layout n β d)
    (eq : ∀ i x, σ (L.put i x) = R.put i (r i x)) (i) (x : Fin (d i))
    (hx : x.val+1 ≠ d i) : count σ (L.put i x) = count (r i) x := by
  let y : Fin (d i) := ⟨x.val+1,by omega⟩
  have e := L.inside_next i x y rfl
  have iff : step σ (L.put i x) ↔ step (r i) x := by
    constructor
    · rintro ⟨z,hz,h⟩
      have zz : z = L.put i y := Fin.ext (hz.trans e.symm)
      rw [zz,eq,eq] at h
      exact ⟨y,rfl,(R.inc i).lt_iff_lt.mp h⟩
    · rintro ⟨z,hz,h⟩
      refine ⟨L.put i z,L.inside_next i x z hz,?_⟩
      rw [eq,eq]
      exact R.inc i h
  simp only [count,iff]

theorem count_outside (L : Layout n α d) (R : Layout n β d)
    (eq : ∀ i x, σ (L.put i x) = R.put i (r i x)) (pos : ∀ i, 0 < d i)
    (hτ : ∀ i, τ (α i) = β i) (i) (x : Fin (d i))
    (hx : x.val+1 = d i) : count σ (L.put i x) = count τ (α i) := by
  have iff : step σ (L.put i x) ↔ step τ (α i) := by
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨j,y,rfl⟩ := L.cov z
      have hr := L.next_rank pos i x hx j y hz
      have ne : j ≠ i := fun e => by subst j; omega
      rw [eq,eq,R.compare ne] at h
      exact ⟨α j,hr,by rwa [hτ,hτ]⟩
    · rintro ⟨z,hz,h⟩
      obtain ⟨j,rfl⟩ := α.surjective z
      have ne : j ≠ i := fun e => by subst j; omega
      let y : Fin (d j) := ⟨0,pos j⟩
      refine ⟨_, L.outside_next i x hx j y hz rfl,?_⟩
      rw [eq,eq,R.compare ne]
      rwa [hτ,hτ] at h
  simp only [count,iff]

theorem desc_layout (L : Layout n α d) (R : Layout n β d)
    (eq : ∀ i x, σ (L.put i x) = R.put i (r i x)) (pos : ∀ i, 0 < d i)
    (hτ : ∀ i, τ (α i) = β i) : desc σ = desc τ + ∑ i, desc (r i) := by
  rw [← sum_count σ, ← L.equiv.sum_comp, Fintype.sum_sigma, ← sum_count τ,
    ← Equiv.sum_comp α (count τ), ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let y : Fin (d i) := ⟨d i-1, by have := pos i; omega⟩
  have last : y.val+1 = d i := by have := pos i; simp only [y]; omega
  have each (x : Fin (d i)) :
      count σ (L.put i x) = (if x = y then count τ (α i) else 0) + count (r i) x := by
    by_cases hx : x = y
    · subst x
      have zero : ¬ step (r i) y := by rintro ⟨z,hz,_⟩; omega
      rw [count_outside L R eq pos hτ _ _ last, if_pos rfl]
      simp [count,zero]
    · rw [count_inside L R eq _ _ (by omega), if_neg hx,zero_add]
  change ∑ x, count σ (L.put i x) = _
  simp only [each,sum_add_distrib,sum_count,sum_ite_eq',mem_univ,if_true]

theorem Diagram.desc_eq (a : Diagram σ τ d r) :
    desc σ = desc τ + ∑ i, desc (r i) :=
  desc_layout a.lhs a.rhs a.eq a.pos (fun _ => rfl)

theorem Diagram.inverse_desc_eq (a : Diagram σ τ d r) :
    desc σ.symm = desc τ.symm + ∑ i, desc (r i).symm := by
  refine desc_layout (r := fun i => (r i).symm) a.rhs a.lhs ?_ a.pos
    (fun i => τ.symm_apply_apply i)
  intro i x
  apply σ.injective
  rw [Equiv.apply_symm_apply,a.eq,Equiv.apply_symm_apply]

def wt (σ : Perm n) : Q := u^(desc σ) * v^(desc σ.symm)

theorem Diagram.weight (a : Diagram σ τ d r) :
    wt σ = wt τ * ∏ i, wt (r i) := by
  simp only [wt, a.desc_eq,a.inverse_desc_eq,pow_add, prod_mul_distrib,← Finset.prod_pow_eq_pow_sum]
  ac_rfl
end
end SimpleTwoSided.Blocks
