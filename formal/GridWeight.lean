import GridLabels
import Common
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical

/-- Coefficient of X^a in X^d/(1-X)^k, including the boundary k=0. -/
def w (k a d : ℕ) : ℚ := if d ≤ a then Nat.multichoose k (a-d) else 0

theorem w_zero (a d : ℕ) : w 0 a d = if d = a then 1 else 0 := by
  rcases lt_trichotomy d a with h | h | h
  · obtain ⟨r,hr⟩ := Nat.exists_eq_succ_of_ne_zero (show a-d ≠ 0 by omega)
    simp [w, h.le, hr, h.ne]
  · subst a
    simp [w]
  · simp [w, h.not_ge, h.ne']

theorem w_succ (k a d : ℕ) : w (k+1) a d = w k a d + w (k+1) a (d+1) := by
  rcases lt_trichotomy d a with h | h | h
  · have he : a-d = (a-(d+1))+1 := by omega
    simp only [w, if_pos h.le, if_pos (show d+1 ≤ a from h), he, Nat.multichoose_succ_succ, Nat.cast_add]
  · subst a
    simp [w]
  · simp [w, h.not_ge, show ¬ d+1 ≤ a by omega]

theorem w_pred (k a d : ℕ) : w k (a+1) (d+1) = w k a d := by
  simp [w]

theorem w_tail (k d : ℕ) : w k 0 (d+1) = 0 := by simp [w]

theorem w_mul (n a d : ℕ) :
    ((n:ℚ)+1) * w (n+2) a (d+1) = ((a:ℚ)-d) * w (n+1) a d := by
  rcases lt_trichotomy d a with h | h | h
  · set r := a-(d+1)
    have he : a-d = r+1 := by omega
    have hm := Nat.choose_succ_right_eq (n+1+r) r
    rw [show n+1+r-r = n+1 by omega] at hm
    have hn : (n+1) * Nat.multichoose (n+2) r = (a-d) * Nat.multichoose (n+1) (a-d) := by
      rw [Nat.multichoose_eq, Nat.multichoose_eq, he, show n+2+r-1 = n+1+r by omega,
        show n+1+(r+1)-1 = n+1+r by omega]
      simpa only [Nat.mul_comm] using hm.symm
    unfold w
    rw [if_pos (show d+1 ≤ a from h), if_pos h.le, ← Nat.cast_sub h.le]
    exact_mod_cast hn
  · subst a
    simp [w]
  · simp [w, h.not_ge, show ¬ d+1 ≤ a by omega]

theorem w_operator (n a d : ℕ) :
    (1+(d:ℚ))*w (n+2) a d + ((n:ℚ)-d)*w (n+2) a (d+1) =
      (1+(a:ℚ))*w (n+1) a d := by
  calc
    _ = (1+(d:ℚ))*w (n+1) a d + ((n:ℚ)+1)*w (n+2) a (d+1) := by
      rw [w_succ (n+1) a d]
      ring
    _ = _ := by rw [w_mul]; ring

theorem w_labels (n a d : ℕ) (hd : d ≤ n) :
    w (n+1) a d = Nat.multichoose (a+1-d) n := by
  by_cases h : d ≤ a
  · rw [w, if_pos h, Nat.multichoose_eq, Nat.multichoose_eq,
      show n+1+(a-d)-1 = n+(a-d) by omega, show a+1-d+n-1 = n+(a-d) by omega,
      Nat.choose_symm_add]
  · rw [w, if_neg h, show a+1-d = 0 by omega]
    cases n
    · omega
    · simp

theorem grid_multiplier (n A : ℕ) (hp : 0 < A) :
    ((n:ℚ)+1) * (Nat.multichoose A (n+1) : ℚ) =
      ((A:ℚ)+n) * (Nat.multichoose A n : ℚ) := by
  have hn : (n+1) * Nat.multichoose A (n+1) = (A+n) * Nat.multichoose A n := by
    rw [Nat.multichoose_eq, Nat.multichoose_eq, Nat.mul_comm (n+1),
      show A+(n+1)-1 = (A+n-1)+1 by omega, ← Nat.add_one_mul_choose_eq,
      show A+n-1+1 = A+n by omega]
  exact_mod_cast hn

end
end SimpleTwoSided.Grid
