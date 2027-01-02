import Common
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SimpleTwoSided.Pos
noncomputable section
variable {k l : ℕ} {a b : Q}

theorem mul (ha : Pos k a) (hb : Pos l b) : Pos (k+l) (a*b) := by
  induction ha with
  | zero => rw [zero_mul]; exact zero _
  | add _ _ h1 h2 => rw [add_mul]; exact h1.add h2
  | term i j c r hr =>
    induction hb with
    | zero => rw [mul_zero]; exact zero _
    | add _ _ h1 h2 => rw [mul_add]; exact h1.add h2
    | term i' j' c' r' hr' =>
      have h := term (i+i') (j+j') (c+c') (r*r') (mul_nonneg hr hr')
      rw [show 2*(i+i')+(j+j')+(c+c')=2*i+j+c+(2*i'+j'+c') by omega,
        map_mul, pow_add, pow_add, pow_add] at h
      convert h using 1
      ring

theorem one : Pos 0 1 := by simpa using term 0 0 0 1 zero_le_one
theorem p_pos : Pos 2 p := by simpa using term 1 0 0 1 zero_le_one
theorem y_pos : Pos 1 y := by simpa using term 0 1 0 1 zero_le_one
theorem z_pos : Pos 1 z := by simpa using term 0 0 1 1 zero_le_one
theorem nat (m : ℕ) : Pos 0 (m:Q) := by
  simpa using term 0 0 0 (m:ℚ) (Nat.cast_nonneg _)

theorem pow (ha : Pos k a) (n : ℕ) : Pos (k*n) (a^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [Nat.mul_succ, pow_succ]; exact ih.mul ha

theorem sum {α : Type*} {s : Finset α} {f : α → Q}
    (hf : ∀ a ∈ s, Pos k (f a)) : Pos k (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zero _
  | @insert x xs h ih =>
    rw [Finset.sum_insert h]
    exact (hf _ (Finset.mem_insert_self _ _)).add (ih fun a ha => hf a (Finset.mem_insert_of_mem ha))

end
end SimpleTwoSided.Pos
