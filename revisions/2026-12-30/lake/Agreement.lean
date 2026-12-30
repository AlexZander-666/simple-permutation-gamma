import Weights
namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries
/-- Agreement in all degrees strictly below n. -/
def Agree (n : ℕ) (f g : PS) : Prop := ∀ k : ℕ, k < n → coeff k f = coeff k g

def Starts (n : ℕ) (f : PS) : Prop := ∀ k : ℕ, k < n → coeff k f = 0

namespace Agree
variable {n m : ℕ} {a b c e : PS}

theorem refl (n : ℕ) (a : PS) : Agree n a a := fun _ _ => rfl
theorem cut_eq (n : ℕ) (a : PS) : Agree n a (cut n a) := fun k hk => by
  rw [cut, coeff_mk, if_pos hk]
theorem symm (h : Agree n a b) : Agree n b a := fun k hk => (h k hk).symm
theorem trans (h : Agree n a b) (h' : Agree n b c) : Agree n a c := fun k hk =>
  (h k hk).trans (h' k hk)
theorem mono (h : Agree n a b) (hm : m ≤ n) : Agree m a b := fun k hk =>
  h k (hk.trans_le hm)
theorem add (h : Agree n a b) (h' : Agree n c e) : Agree n (a+c) (b+e) := fun k hk => by
  rw [map_add, map_add, h k hk, h' k hk]
theorem sub (h : Agree n a b) (h' : Agree n c e) : Agree n (a-c) (b-e) := fun k hk => by
  rw [map_sub, map_sub, h k hk, h' k hk]
theorem mul (h : Agree n a b) (h' : Agree n c e) : Agree n (a*c) (b*e) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  have eq : i+j=k := Finset.mem_antidiagonal.mp hij
  exact congrArg₂ (· * ·) (h i (by omega)) (h' j (by omega))

theorem left (h : Agree n a b) (c : PS) : Agree n (c*a) (c*b) := (refl n c).mul h
theorem right (h : Agree n a b) (c : PS) : Agree n (a*c) (b*c) := h.mul (refl n c)
theorem delay (h : Agree n a b) (hc : Starts m c) : Agree (n+m) (a*c) (b*c) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl ?_
  rintro ⟨i,j⟩ hij
  have eq : i+j=k := Finset.mem_antidiagonal.mp hij
  change coeff i a * coeff j c = coeff i b * coeff j c
  by_cases hx : i<n
  · rw [h i hx]
  · rw [hc j (by omega), mul_zero, mul_zero]

theorem delayLeft (h : Agree n a b) (hc : Starts m c) : Agree (n+m) (c*a) (c*b) := by
  rw [mul_comm c, mul_comm c]
  exact h.delay hc

theorem step (h : Agree n a b) (h' : Agree n c e)
    (hc : Starts 1 c) (hb : Starts 1 b) : Agree (n+1) (a*c) (b*e) :=
  (h.delay hc).trans (h'.delayLeft hb)

theorem deriv (h : Agree n a b) : Agree (n-1) (dx a) (dx b) := by
  intro k hk
  rw [coeff_derivative, coeff_derivative, h (k+1) (by omega)]

end Agree

namespace Starts
variable {n m : ℕ} {a b : PS}
theorem of_zero (h : constantCoeff a = 0) : Starts 1 a := by
  intro k hk
  rw [show k=0 by omega, coeff_zero_eq_constantCoeff_apply, h]
theorem coeff0 (h : Starts 1 a) : constantCoeff a = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  exact h 0 (by decide)
theorem mono (h : Starts n a) (hm : m ≤ n) : Starts m a := fun k hk =>
  h k (hk.trans_le hm)
theorem sub (h : Starts n a) (h' : Starts n b) : Starts n (a-b) := fun k hk => by
  rw [map_sub,h k hk,h' k hk, sub_zero]
theorem cut_eq (h : Starts n a) (m : ℕ) : Starts n (cut m a) := by
  intro k hk
  simp [cut,h k hk]
theorem mul (h : Starts n a) (b : PS) : Starts n (a*b) := by
  intro k hk
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  rintro ⟨i,j⟩ hij
  have eq : i+j=k := Finset.mem_antidiagonal.mp hij
  exact (congrArg (· * coeff j b) (h i (by omega))).trans (zero_mul _)
theorem left (h : Starts n a) (b : PS) : Starts n (b*a) := by
  rw [mul_comm]; exact h.mul _
theorem xpow (n : ℕ) : Starts n (X^n) := fun k hk => by rw [coeff_X_pow, if_neg hk.ne]
theorem deriv (h : Starts n a) : Starts (n-1) (dx a) := fun k hk => by
  rw [coeff_derivative, h (k+1) (by omega), zero_mul]
end Starts
end
end SimpleTwoSided.Formal
