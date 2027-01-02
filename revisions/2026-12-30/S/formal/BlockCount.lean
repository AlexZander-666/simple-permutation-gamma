import BlockDescent
import BlockCut
import Mathlib.Algebra.BigOperators.Fin
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset PowerSeries
variable {n k : ℕ} {σ : Perm n} {τ : Perm k} {d : Fin k → ℕ} {r : Patterns d}

abbrev Test := (n : ℕ) → Perm n → Prop
def series (A : Test) : PS :=
  mk (fun n => ∑ σ : Perm n, if A n σ then wt σ else 0)
def allT : Test := fun n _ => 0 < n
def Allowed (A : Fin k → Test) (r : Patterns d) : Prop := ∀ i, A i (d i) (r i)
def locus (τ : Perm k) (A : Fin k → Test) (σ : Perm n) (d : Fin k → ℕ) :=
  ∃ r : Patterns d, Allowed A r ∧ Nonempty (Diagram σ τ d r)
def assembled (τ : Perm k) (A : Fin k → Test) : Test := fun _ σ => ∃ d, locus τ A σ d
def Rigid (τ : Perm k) (A : Fin k → Test) :=
  ∀ {n} (σ : Perm n) {d d'}, locus τ A σ d → locus τ A σ d' → d = d'

@[simp] theorem coeff_series (A : Test) (n) :
    coeff n (series A) = ∑ σ : Perm n, if A n σ then wt σ else 0 := coeff_mk _ _

theorem series_all : series allT = F := by
  ext n
  rw [coeff_series,F,coeff_mk]
  by_cases h : n = 0
  · simp [h,allT]
  · simp [allT,h,Nat.pos_of_ne_zero h,allQ,wt]

theorem sum_event {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P]
    (uniq : ∀ i j, P i → P j → i = j) (w : Q) :
    (∑ i ∈ s, if P i then w else 0) = if ∃ i ∈ s, P i then w else 0 := by
  split_ifs with e
  · obtain ⟨i,hi,pi⟩ := e
    rw [sum_eq_single_of_mem i hi,if_pos pi]
    exact fun j _ ne => if_neg (fun pj => ne (uniq j i pj pi))
  · exact sum_eq_zero (fun i hi => if_neg (fun pi => e ⟨i,hi,pi⟩))

theorem weight_to_diagram (τ : Perm k) (A : Fin k → Test)
    (positive : ∀ i n σ, A i n σ → 0 < n)
    (size : ∑ i, d i = n) (r : Patterns d) :
    wt τ * (∏ i, if A i (d i) (r i) then wt (r i) else 0) =
      ∑ σ : Perm n, if Allowed A r ∧ Nonempty (Diagram σ τ d r) then wt σ else 0 := by
  by_cases h : Allowed A r
  · obtain ⟨σ,⟨a⟩⟩ := Diagram.inflate τ d r (fun i => positive _ _ _ (h i)) size
    rw [sum_eq_single_of_mem σ (mem_univ _),if_pos ⟨h,⟨a⟩⟩,a.weight]
    · exact congrArg (wt τ * ·) (prod_congr rfl fun i _ => if_pos (h i))
    · intro σ' _ ne
      exact if_neg (fun e => ne (e.2.some.unique_perm a))
  · have z : ∃ i, ¬ A i (d i) (r i) := not_forall.mp h
    obtain ⟨i,hi⟩ := z
    rw [prod_eq_zero (mem_univ i) (if_neg hi),mul_zero]
    exact (sum_eq_zero fun _ _ => if_neg fun e => h e.1).symm

theorem count_patterns (τ : Perm k) (A : Fin k → Test)
    (positive : ∀ i n σ, A i n σ → 0 < n) (size : ∑ i, d i = n) :
    wt τ * (∏ i, coeff (d i) (series (A i))) =
      ∑ σ : Perm n, if locus τ A σ d then wt σ else 0 := by
  simp only [coeff_series]
  rw [Fintype.prod_sum (κ := fun i => Perm (d i)),mul_sum]
  simp_rw [weight_to_diagram τ A positive size]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  rw [sum_event _ (fun r : Patterns d => Allowed A r ∧ Nonempty (Diagram σ τ d r))
    (fun _ _ e e' => e.2.some.unique_pattern e'.2.some)]
  by_cases e : locus τ A σ d
  · obtain ⟨r,hr⟩ := e
    rw [if_pos ⟨r,mem_univ _,hr⟩, if_pos (show locus τ A σ d from ⟨r,hr⟩)]
  · rw [if_neg (fun h => e ⟨h.choose,h.choose_spec.2⟩),if_neg e]

theorem count_lengths (τ : Perm k) (A : Fin k → Test) (h : Rigid τ A) (σ : Perm n) :
    (∑ d ∈ finsuppAntidiag (univ : Finset (Fin k)) n,
      if locus τ A σ d then wt σ else 0) =
      if assembled τ A n σ then wt σ else 0 := by
  rw [sum_event _ (fun d : Fin k →₀ ℕ => locus τ A σ d)
    (fun _ _ e e' => Finsupp.ext fun i => congrFun (h σ e e') i)]
  have iff : (∃ d ∈ finsuppAntidiag (univ : Finset (Fin k)) n, locus τ A σ d) ↔
      assembled τ A n σ := by
    constructor
    · rintro ⟨d,_,hd⟩
      exact ⟨d,hd⟩
    · rintro ⟨d,hd⟩
      obtain ⟨f,hf⟩ := (Finsupp.equivFunOnFinite (α := Fin k) (M := ℕ)).surjective d
      change (⇑f) = d at hf
      subst d
      refine ⟨f,mem_finsuppAntidiag.mpr ⟨?_,subset_univ _⟩,hd⟩
      obtain ⟨r,_,⟨a⟩⟩ := hd
      exact a.lhs.size
  simp only [iff]

theorem coeff_assembly (τ : Perm k) (A : Fin k → Test)
    (positive : ∀ i n σ, A i n σ → 0 < n) (h : Rigid τ A) (n) :
    wt τ * coeff n (∏ i, series (A i)) = coeff n (series (assembled τ A)) := by
  rw [coeff_prod,mul_sum,coeff_series]
  trans (∑ d ∈ finsuppAntidiag (univ : Finset (Fin k)) n,
    ∑ σ : Perm n, if locus τ A σ d then wt σ else 0)
  · exact sum_congr rfl fun d hd => count_patterns τ A positive (mem_finsuppAntidiag.mp hd).1
  rw [sum_comm]
  exact sum_congr rfl fun σ _ => count_lengths τ A h σ

theorem rigid_simple (hs : simple τ) (hk : 3 ≤ k) (A : Fin k → Test) : Rigid τ A := by
  rintro n σ d d' ⟨r,_,⟨a⟩⟩ ⟨r',_,⟨b⟩⟩
  have h := a.proj.unique b.proj (fun x y =>
    ⟨b.proj.fiber_le a.proj hs hk (by omega) x y, a.proj.fiber_le b.proj hs hk (by omega) x y⟩)
  exact a.lhs.size_eq b.lhs (funext fun x => Fin.ext (h.2 x))

theorem assembled_all (τ : Perm k) (σ : Perm n) :
    assembled τ (fun _ => allT) n σ ↔ Nonempty (Proj σ τ) := by
  constructor
  · rintro ⟨d,r,_,⟨a⟩⟩
    exact ⟨a.proj⟩
  · rintro ⟨a⟩
    obtain ⟨d,r,b,_⟩ := Diagram.extract a
    exact ⟨d,r,b.pos,⟨b⟩⟩

theorem count_simple (hs : simple τ) (hk : 3 ≤ k) (n) :
    wt τ * coeff n (F^k) = ∑ σ : Perm n, if Nonempty (Proj σ τ) then wt σ else 0 := by
  have h := coeff_assembly τ (fun _ => allT) (fun _ _ _ e => e) (rigid_simple hs hk _) n
  simpa only [series_all,prod_const,card_univ,Fintype.card_fin,coeff_series,assembled_all] using h

end
end SimpleTwoSided.Blocks
