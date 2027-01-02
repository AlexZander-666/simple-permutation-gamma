import Claim
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace SimpleTwoSided
namespace Basis
noncomputable section
open Polynomial
abbrev B := Polynomial (Polynomial ℕ)
def ev : P →+* B := MvPolynomial.eval₂Hom (Nat.castRingHom B)
  (fun i : Fin 2 => if i=0 then (X : B) else C (X : Polynomial ℕ))

theorem ev_s : ev s = X := by
  rw [s,ev,MvPolynomial.eval₂Hom_X']
  rfl

theorem ev_t : ev t = C X := by
  rw [t,ev,MvPolynomial.eval₂Hom_X']
  rfl

def probe (i j : ℕ) (f : P) : ℕ := ((ev f).coeff i).coeff (i+j)

theorem probe_sum {α : Type} (s' : Finset α) (f : α → P) (i j : ℕ) :
    probe i j (∑ a ∈ s', f a) = ∑ a ∈ s', probe i j (f a) := by
  simp only [probe,map_sum,Polynomial.finsetSum_coeff]

theorem probe_scale (i j k : ℕ) (f : P) :
    probe i j ((k : P)*f) = k*probe i j f := by
  simp only [probe, map_mul,map_natCast,Polynomial.coeff_natCast_mul,Nat.cast_id]

theorem ev_basis (n a b : ℕ) :
    ev (basis n a b) = X^a * ((C X)^a*(X+C X)^b*(1+X*C X)^(n-1-2*a-b)) := by
  simp only [basis,map_pow,map_mul,map_add,map_one,ev_s,ev_t]
  rw [mul_pow (X : B) (C X : B) a]
  simp only [mul_assoc]

theorem above (n i j a b : ℕ) (h : i<a) : probe i j (basis n a b) = 0 := by
  simp only [probe,ev_basis,coeff_X_pow_mul',if_neg (Nat.not_le_of_lt h),coeff_zero]

theorem pivot (n i j b : ℕ) :
    probe i j (basis n i b) = if j=b then 1 else 0 := by
  unfold probe
  rw [ev_basis,coeff_X_pow_mul',if_pos (le_refl i),Nat.sub_self,coeff_zero_eq_eval_zero]
  simp only [eval_mul,eval_pow,eval_C,eval_add,eval_X,eval_one,zero_add,zero_mul,
    add_zero,one_pow,mul_one,← pow_add,coeff_X_pow,Nat.add_right_inj]

def entry (n i j : ℕ) (g : ℕ → ℕ → ℕ) (a b : ℕ) : ℕ :=
  if 2*a+b ≤ n-1 then g a b * probe i j (basis n a b) else 0

theorem probe_expansion (n i j : ℕ) (g : ℕ → ℕ → ℕ) :
    probe i j (expansion n g) =
    ∑ a ∈ Finset.range n, ∑ b ∈ Finset.range n, entry n i j g a b := by
  unfold expansion
  rw [probe_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [probe_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : 2*a+b ≤ n-1
  · simp only [entry, h, if_true, probe_scale]
  · simp [entry,h,probe]

theorem probe_row (n i j : ℕ) (g : ℕ → ℕ → ℕ) (hn : 1≤n) (h : 2*i+j≤n-1) :
    (∑ b ∈ Finset.range n, entry n i j g i b) = g i j := by
  rw [Finset.sum_eq_single j]
  · simp [entry,h,pivot]
  · intro b _ hb
    simp [entry,pivot,Ne.symm hb]
  · intro hj
    exact False.elim (hj (Finset.mem_range.mpr (by omega)))

theorem unique {n : ℕ} (hn : 1 ≤ n) (g h : ℕ → ℕ → ℕ)
    (eq : expansion n g = expansion n h) :
    ∀ i j, 2*i+j ≤ n-1 → g i j = h i j := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro j ij
    have eq' := congrArg (probe i j) eq
    rw [probe_expansion,probe_expansion] at eq'
    have hi : i ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ (fun a =>
      ∑ b ∈ Finset.range n, entry n i j h a b) hi,
      probe_row n i j g hn ij,probe_row n i j h hn ij] at eq'
    have tail :
        (∑ a ∈ (Finset.range n).erase i, ∑ b ∈ Finset.range n, entry n i j g a b) =
        (∑ a ∈ (Finset.range n).erase i, ∑ b ∈ Finset.range n, entry n i j h a b) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      have ne := (Finset.mem_erase.mp ha).1
      rcases Nat.lt_or_gt_of_ne ne with lt | lt
      · by_cases hv : 2*a+b ≤ n-1
        · simp [entry,hv,ih a lt b hv]
        · simp [entry,hv]
      · simp [entry,above n i j a b lt]
    rw [tail] at eq'
    exact Nat.add_right_cancel eq'

end
end Basis
end SimpleTwoSided
