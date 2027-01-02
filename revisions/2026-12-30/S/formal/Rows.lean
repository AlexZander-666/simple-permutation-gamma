import Coordinates

namespace SimpleTwoSided.Examples.Rows
noncomputable section
open Formal

/-- Independent variables in the coefficient ring used in the manuscript. -/
abbrev R := MvPolynomial (Fin 3) ℚ
def a : R := MvPolynomial.X 0
def b : R := MvPolynomial.X 1
def c : R := MvPolynomial.X 2

def reprAt (n : ℕ) (g : ℕ → ℕ → ℕ) : R :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    (g i j : R) * (if 2*i+j ≤ n-1 then a^i*b^j*c^(n-1-2*i-j) else 0)

theorem reprPoint {n : ℕ} (i j r : ℕ) (h : 2*i+j < n) :
    reprAt n (point i j r) = (r:R) * (a^i*b^j*c^(n-1-2*i-j)) := by
  rw [reprAt, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)),
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp [point, show 2*i+j ≤ n-1 by omega]
  all_goals intro k _ hk
  all_goals simp [point, hk]

theorem reprAdd (n : ℕ) (g h : ℕ → ℕ → ℕ) :
    reprAt n (g+h) = reprAt n g + reprAt n h := by
  simp only [reprAt, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

theorem g4 : reprAt 4 gamma4 = a*b := by
  rw [gamma4, reprPoint 1 1 1 (by decide)]
  norm_num

theorem g6 : reprAt 6 gamma6 = a*b^2*c + 5*a^2*c + 14*a^2*b := by
  rw [gamma6, reprAdd, reprAdd, reprPoint 1 2 1 (by decide),
    reprPoint 2 0 5 (by decide), reprPoint 2 1 14 (by decide)]
  norm_num [mul_assoc]

def sub : R →+* Q := MvPolynomial.eval₂Hom MvPolynomial.C
  (fun i => if i=0 then p else if i=1 then y else z)

theorem substVars : sub a = p ∧ sub b = y ∧ sub c = z := by
  simp [sub, a, b, c, MvPolynomial.eval₂Hom_X']

theorem substRepr (n : ℕ) (g : ℕ → ℕ → ℕ) :
    sub (reprAt n g) = liftP (expansion n g) := by
  simp only [reprAt, Bridge.lift_expansion, map_sum, map_mul, map_natCast,
    apply_ite sub, map_zero, map_pow, substVars.1, substVars.2.1, substVars.2.2,
    mul_ite, mul_zero]

def P4 := MvPolynomial.pderiv 0 (reprAt 4 gamma4)
def T4 := MvPolynomial.pderiv 1 (reprAt 4 gamma4) +
    MvPolynomial.pderiv 2 (reprAt 4 gamma4)

theorem derivatives : P4 = b ∧ T4 = a := by
  simp [P4, T4, g4, a, b, MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 3) ≠ 2),
    MvPolynomial.pderiv_X_of_ne (by decide : (1:Fin 3) ≠ 2)]

def rowB : R := ((9-7)*c + (9-5)*b)*a^2
def rowR : R := a^2*c + (a*b)*(4*a)
def rowM : R := a*((b*c+4*a)*P4 + 2*(c+b)*T4)

theorem rowB_eq : rowB = 2*a^2*c + 4*a^2*b := by
  unfold rowB
  ring

theorem rowR_eq : rowR = a^2*c + 4*a^2*b := by
  unfold rowR
  ring

theorem rowM_eq : rowM = a*b^2*c + 2*a^2*c + 6*a^2*b := by
  rw [rowM, derivatives.1, derivatives.2]
  ring

theorem total : rowB + rowR + rowM = reprAt 6 gamma6 := by
  rw [rowB_eq, rowR_eq, rowM_eq, g6]
  ring

open PowerSeries in
theorem matchRows :
    sub rowB = linear 5 (coeff 5 S) ∧
    sub rowR = coeff 6 purePart ∧
    sub rowM = coeff 6 mixedPart := by
  simp only [rowB_eq, rowR_eq, rowM_eq, table6.1, table6.2.1, table6.2.2,
    map_add, map_mul, map_pow, map_ofNat, substVars.1, substVars.2.1, substVars.2.2,
    and_self]

theorem matchTotal : sub (rowB + rowR + rowM) = enumQ 6 :=
  (congrArg sub total).trans
    ((substRepr 6 gamma6).trans (congrArg liftP expansion6.symm))

#print axioms reprPoint
#print axioms reprAdd
#print axioms g4
#print axioms g6
#print axioms substVars
#print axioms substRepr
#print axioms derivatives
#print axioms rowB_eq
#print axioms rowR_eq
#print axioms rowM_eq
#print axioms total
#print axioms matchRows
#print axioms matchTotal
end
end SimpleTwoSided.Examples.Rows
