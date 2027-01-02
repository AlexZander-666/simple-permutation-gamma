import PosOps
import SeriesBase

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

/-- Negative weight admits only the zero coefficient. -/
def Gr (w : ℤ) (a : Q) : Prop := Pos w.toNat a ∧ (w < 0 → a = 0)

namespace Gr
variable {i j : ℤ} {a b : Q}
theorem zero (w) : Gr w 0 := ⟨Pos.zero _,fun _ => rfl⟩
theorem ofPos {k : ℕ} (h : Pos k a) : Gr k a :=
  ⟨by simpa using h,fun hneg => by omega⟩
theorem add (ha : Gr i a) (hb : Gr i b) : Gr i (a+b) :=
  ⟨ha.1.add hb.1, fun hi => by rw [ha.2 hi,hb.2 hi,zero_add]⟩
theorem mul (ha : Gr i a) (hb : Gr j b) : Gr (i+j) (a*b) := by
  by_cases hi : i < 0
  · rw [ha.2 hi,zero_mul]; exact zero _
  by_cases hj : j < 0
  · rw [hb.2 hj,mul_zero]; exact zero _
  exact ⟨by rw [show (i+j).toNat = i.toNat+j.toNat by omega]; exact ha.1.mul hb.1,
    fun h => by omega⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Q}
    (hf : ∀ a ∈ s, Gr i (f a)) : Gr i (∑ a ∈ s, f a) :=
  ⟨Pos.sum fun a h => (hf a h).1, fun hi => Finset.sum_eq_zero fun a h => (hf a h).2 hi⟩
end Gr

def GP (w : ℤ) (f : PS) : Prop := ∀ n : ℕ, Gr (n+w) (coeff n f)

namespace GP
variable {i j : ℤ} {f g : PS}

theorem add (hf : GP i f) (hg : GP i g) : GP i (f+g) := fun n => by
  rw [map_add]; exact (hf n).add (hg n)

theorem mul (hf : GP i f) (hg : GP j g) : GP (i+j) (f*g) := by
  intro n
  rw [coeff_mul]
  apply Gr.sum
  rintro ⟨a,b⟩ hab
  have h : a+b=n := Finset.mem_antidiagonal.mp hab
  rw [show (n:ℤ)+(i+j) = (a+i)+(b+j) by omega]
  exact (hf a).mul (hg b)

theorem const {k : ℕ} {a : Q} (ha : Pos k a) : GP k (C a) := by
  intro n
  rw [coeff_C]
  split
  · subst n; simpa only [Nat.cast_zero,zero_add] using Gr.ofPos ha
  · exact Gr.zero _

theorem x : GP (-1) X := by
  intro n
  rw [coeff_X]
  split
  · subst n; exact Gr.ofPos Pos.one
  · exact Gr.zero _

theorem one : GP 0 1 := by simpa using const Pos.one
theorem cp : GP 2 (C p) := const Pos.p_pos
theorem cy : GP 1 (C y) := const Pos.y_pos
theorem cz : GP 1 (C z) := const Pos.z_pos
theorem nat (n : ℕ) : GP 0 (n : PS) := by simpa using const (Pos.nat n)
theorem two : GP 0 2 := by simpa using nat 2
theorem four : GP 0 4 := by simpa using nat 4
theorem five : GP 0 5 := by simpa using nat 5
theorem six : GP 0 6 := by simpa using nat 6
theorem ten : GP 0 10 := by simpa using nat 10
theorem twelve : GP 0 12 := by simpa using nat 12

theorem pow (hf : GP i f) (n : ℕ) : GP (i*n) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ,Nat.cast_succ,mul_add,mul_one]; exact ih.mul hf

theorem deriv (hf : GP i f) : GP (i+1) (dx f) := by
  intro n
  rw [coeff_derivative, ← Nat.cast_succ, show (n:ℤ)+(i+1) = ((n+1:ℕ):ℤ)+i+0 by omega]
  exact (hf (n+1)).mul (Gr.ofPos (Pos.nat (n+1)))

end GP

def cut (n : ℕ) (f : PS) : PS := mk fun k => if k<n then coeff k f else 0

theorem GP_cut {w : ℤ} {n : ℕ} {f : PS}
    (h : ∀ k : ℕ, k<n → Gr (k+w) (coeff k f)) : GP w (cut n f) := by
  intro k
  rw [cut,coeff_mk]
  split
  · exact h k ‹_›
  · exact Gr.zero _

end
end SimpleTwoSided.Formal
