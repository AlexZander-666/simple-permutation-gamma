import Common
import Mathlib.Tactic.Positivity

namespace SimpleTwoSided.Formal
noncomputable section

def D := (1-u)*(1-v)
def moment (a : Q) : Q := u*du a + v*dv a + p*du (dv a)
def linear (n : ℕ) (a : Q) : Q :=
  (((n:Q)-2)*p-1)*a + p*((1-u)*du a+(1-v)*dv a) +
    (MvPolynomial.C (((n:ℚ)+1)⁻¹))*D*moment a

def LinearGoal : Prop :=
  ∀ i j l n : ℕ, n = 1+2*i+j+l → 1 ≤ i →
    n+2 ≤ (i+1)*(i+1+j) → n ≤ (i+1)*(i+1+l) →
    Pos n (linear n (p^i*y^j*z^l))

theorem linear_scale (n : ℕ) (a : Q) :
    ((n:Q)+1) * linear n a =
    ((n:Q)+1)*((((n:Q)-2)*p-1)*a+p*((1-u)*du a+(1-v)*dv a))+ D*moment a := by
  have h : ((n:Q)+1) * MvPolynomial.C (((n:ℚ)+1)⁻¹) = 1 := by
    have hn : (n:ℚ) + 1 ≠ 0 := by positivity
    simpa only [map_mul, map_add, map_natCast, map_one] using
      congrArg (MvPolynomial.C : ℚ →+* Q) (mul_inv_cancel₀ hn)
  rw [linear, mul_add, ← mul_assoc, ← mul_assoc, h, one_mul]
end
end SimpleTwoSided.Formal
