import BridgeAlgebra
import PosOps
import Mathlib.Tactic.LinearCombination

namespace SimpleTwoSided.Bridge
noncomputable section
open Cert

def low1 (a : Q) (m : ℕ) := (m:Q)*a^(m-1)
def low2 (a : Q) (m : ℕ) := (m:Q)*((m:Q)-1)*a^(m-2)

theorem restore_one (a : Q) (m : ℕ) : a*low1 a m = (m:Q)*a^m := by
  cases m with
  | zero => simp [low1]
  | succ m => rw [low1,Nat.add_sub_cancel,pow_succ]; ring

theorem restore_two (a : Q) (m : ℕ) :
    a^2*low2 a m = (m:Q)*((m:Q)-1)*a^m := by
  match m with
  | 0 => simp [low2]
  | 1 => simp [low2]
  | m+2 => rw [low2,Nat.add_sub_cancel,pow_add]; ring

/-- The two shifted contributions from a single exponent m in (12).
    Use (a,b) = (y,z) or (z,y), respectively. -/
def lower (a b : Q) (i m k n : ℕ) : Q :=
  p^i*b^k * (p*b*low2 a m + (2*(n:Q)+3-m)*p*low1 a m)

theorem lower_scaled (a b : Q) (i m k n : ℕ) :
    (W p a b)^2 * lower a b i m k n =
      ((m:Q)*((m:Q)-1)*p*b*(p*b)^2 + (m:Q)*(2*(n:Q)+3-m)*p*(p*b)*W p a b) *
      (p^i*a^m*b^k) := by
  unfold W lower
  linear_combination p^3*b^3*(p^i*b^k)*restore_two a m +
    p^3*a*b^2*(2*(n:Q)+3-m)*(p^i*b^k)*restore_one a m

theorem pos_lower {a b : Q} (ha : Pos 1 a) (hb : Pos 1 b) (i m k n : ℕ)
    (hn : n = 1+2*i+m+k) : Pos n (lower a b i m k n) := by
  have h2 : Pos (m+1) (p*b*low2 a m) := by
    by_cases hm : 2 ≤ m
    · have hcoef : Pos 0 ((m:Q)-1) := by
        have h := Pos.nat (m-1)
        rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one] at h
        exact h
      have h := (Pos.p_pos.mul hb).mul (((Pos.nat m).mul hcoef).mul (ha.pow (m-2)))
      rw [show 2+1+(0+0+1*(m-2)) = m+1 by omega] at h
      exact h
    · rcases show m=0 ∨ m=1 by omega with rfl|rfl <;> simp [low2] <;> exact Pos.zero _
  have h1 : Pos (m+1) ((2*(n:Q)+3-m)*p*low1 a m) := by
    by_cases hm : 1 ≤ m
    · have hcoef : Pos 0 (2*(n:Q)+3-m) := by
        have h := Pos.nat (2*n+3-m)
        rw [Nat.cast_sub (by omega : m ≤ 2*n+3)] at h
        push_cast at h
        exact h
      have h := (hcoef.mul Pos.p_pos).mul ((Pos.nat m).mul (ha.pow (m-1)))
      rw [show 0+2+(0+1*(m-1)) = m+1 by omega] at h
      exact h
    · have : m = 0 := by omega
      simp [this,low1]
      exact Pos.zero _
  have h := ((Pos.p_pos.pow i).mul (hb.pow k)).mul (h2.add h1)
  rw [show 2*i+1*k+(m+1)=n by omega] at h
  exact h

end
end SimpleTwoSided.Bridge
