import Claim
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Data.Rat.Cast.Order

namespace SimpleTwoSided
noncomputable section
open scoped Classical
abbrev Q := MvPolynomial (Fin 2) ℚ
abbrev PS := PowerSeries Q
def u : Q := MvPolynomial.X 0
def v : Q := MvPolynomial.X 1
def p : Q := u * v
def y : Q := u + v
def z : Q := 1 + p
def liftP : P →+* Q := MvPolynomial.map (Nat.castRingHom ℚ)
def enumQ (n : ℕ) := liftP (enumerator n)
def allQ (n : ℕ) : Q :=
  ∑ σ : Equiv.Perm (Fin n), u^(desc σ) * v^(desc σ.symm)
def small (n : ℕ) : Q := if 4 ≤ n then enumQ n else 0
def F : PS := PowerSeries.mk (fun n => if n=0 then 0 else allQ n)
def S : PS := PowerSeries.mk small
def du (f : Q) : Q := MvPolynomial.pderiv 0 f
def dv (f : Q) : Q := MvPolynomial.pderiv 1 f

/-- The cone of homogeneous expressions in p,y,z of weight k. -/
inductive Pos : ℕ → Q → Prop
  | zero (k : ℕ) : Pos k 0
  | add {k : ℕ} {a b : Q} : Pos k a → Pos k b → Pos k (a + b)
  | term (i j l : ℕ) (r : ℚ) (hr : 0 ≤ r) :
      Pos (2*i+j+l) ((MvPolynomial.C r) * (p^i * y^j * z^l))

open PowerSeries in
def BlockGoal : Prop :=
  (1+F)*(1+C p*F)*(subst F S + X + F) = F*(1+C p*F) + F*(1+F)

def GridGoal : Prop :=
  ∀ n : ℕ,
  ((n:Q)+1) * allQ (n+1) =
    ((n:Q)+1) * (1+n*p) * allQ n +
    u*(1-u)*(1+n*v)*du (allQ n) + v*(1-v)*(1+n*u)*dv (allQ n) +
    p*((1-u)*(1-v))*du (dv (allQ n))

def IntegralGoal : Prop := ∀ n : ℕ, 1 ≤ n → Pos (n-1) (enumQ n) →
    ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g

def SupportGoal : Prop := ∀ (n : ℕ) (g : ℕ → ℕ → ℕ), 4 ≤ n →
    enumerator n = expansion n g → ∀ (i j : ℕ), 2*i+j ≤ n-1 → g i j ≠ 0 →
    1 ≤ i ∧ n+2 ≤ (i+1)*(i+1+j) ∧ n ≤ (i+1)*(i+1+(n-1-2*i-j))

def LowGoal : Prop := ∀ n : ℕ, 1 ≤ n → n < 4 →
    ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g
end
end SimpleTwoSided
