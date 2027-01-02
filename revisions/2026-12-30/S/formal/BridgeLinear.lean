import BridgeOperator
import BridgeLower

namespace SimpleTwoSided.Bridge
noncomputable section
open Cert Formal

def lead (i j l n : ℕ) : Q :=
    (((i:Q)+1)*((i:Q)+1+j)-n-2)*z + (((i:Q)+1)*((i:Q)+1+l)-n)*y

/-- Equation (12), including the vanishing terms when either exponent is small. -/
theorem formula (n i j l : ℕ) (hn : n = 1+2*i+j+l) :
    ((n:Q)+1)*linear n (p^i*y^j*z^l) =
      lead i j l n * (p^i*y^j*z^l) + lower y z i j l n + lower z y i l j n := by
  apply mul_left_cancel₀ (pow_ne_zero 2 W_ne)
  have hz := lower_scaled z y i l j n
  rw [show W p z y = W p y z by unfold W; ring,
    show p^i*z^l*y^j = p^i*y^j*z^l by ring] at hz
  rw [op_to_T n i j l hn, mul_add ((W p y z)^2), mul_add ((W p y z)^2),
    lower_scaled,hz]
  unfold lead T
  ring

theorem pos_lead (n i j l : ℕ) (hj : n+2 ≤ (i+1)*(i+1+j)) (hl : n ≤ (i+1)*(i+1+l)) :
    Pos 1 (lead i j l n) := by
  have a := Pos.nat ((i+1)*(i+1+j)-(n+2))
  have b := Pos.nat ((i+1)*(i+1+l)-n)
  rw [Nat.cast_sub hj,Nat.cast_add,← sub_sub] at a
  rw [Nat.cast_sub hl] at b
  push_cast at a b
  exact (a.mul Pos.z_pos).add (b.mul Pos.y_pos)

theorem pos_unscale {n : ℕ} {f : Q} (h : Pos n (((n:Q)+1)*f)) : Pos n f := by
  have hr : 0 ≤ ((n:ℚ)+1)⁻¹ := by positivity
  have hc : Pos 0 (MvPolynomial.C (((n:ℚ)+1)⁻¹)) := by
    simpa using Pos.term 0 0 0 _ hr
  have h1 : MvPolynomial.C (((n:ℚ)+1)⁻¹) * ((n:Q)+1) = 1 := by
    have hn : (n:ℚ)+1 ≠ 0 := by positivity
    simpa only [map_mul,map_add,map_one,map_natCast] using
      congrArg (MvPolynomial.C : ℚ →+* Q) (inv_mul_cancel₀ hn)
  have h2 := hc.mul h
  rw [zero_add, ← mul_assoc, h1, one_mul] at h2
  exact h2

theorem linear_main : Formal.LinearGoal := by
  intro i j l n hn _ hj hl
  apply pos_unscale
  rw [formula n i j l hn]
  have h := (pos_lead n i j l hj hl).mul
    (((Pos.p_pos.pow i).mul (Pos.y_pos.pow j)).mul (Pos.z_pos.pow l))
  rw [show 1+(2*i+1*j+1*l) = n by omega] at h
  exact (h.add (pos_lower Pos.y_pos Pos.z_pos i j l n hn)).add
    (pos_lower Pos.z_pos Pos.y_pos i l j n (by omega))

end
end SimpleTwoSided.Bridge
