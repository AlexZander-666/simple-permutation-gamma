import G21HMain

namespace SimpleTwoSided.G21H

abbrev Index (n : ℕ) := {a : ℕ × ℕ // 2*a.1 + a.2 ≤ n-1}

def extend {n : ℕ} (f : Index n → ℕ) (i j : ℕ) : ℕ :=
  if h : 2*i+j ≤ n-1 then f ⟨(i,j), h⟩ else 0

/-- Restricting a witness to the legal indices and extending by zero does
not change its expansion. -/
theorem restrict_expansion (n : ℕ) (g : ℕ → ℕ → ℕ) :
    expansion n (extend (n := n) (fun a => g a.val.1 a.val.2)) = expansion n g :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    if h : 2*i+j ≤ n-1 then by simp [extend, h] else by simp [h]

/-- The indexed family itself is unique, with no off-triangle entries. -/
theorem triangle : ∀ n : ℕ, 1 ≤ n →
    ∃! f : Index n → ℕ, enumerator n = expansion n (extend f) :=
  fun n hn => (main n hn).elim fun g hg =>
    ⟨fun a => g a.val.1 a.val.2, hg.1.trans (restrict_expansion n g).symm,
     fun f hf => funext fun a =>
       (show extend f a.val.1 a.val.2 = f a from dif_pos a.property).symm.trans
         (hg.2 (extend f) hf a.val.1 a.val.2 a.property)⟩

end SimpleTwoSided.G21H
