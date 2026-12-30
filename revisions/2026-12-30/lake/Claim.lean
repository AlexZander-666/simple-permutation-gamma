import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Original statement. Labels and values are simultaneously shifted down by 1.
   This file defines a target, and makes no claim that it has a proof. -/
namespace SimpleTwoSided
noncomputable section
open scoped BigOperators Classical
abbrev P := MvPolynomial (Fin 2) ℕ
def s : P := MvPolynomial.X 0
def t : P := MvPolynomial.X 1

def simple {n : ℕ} (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ (a b k : ℕ), 2 ≤ k → k < n → a + k ≤ n → b + k ≤ n →
    ¬ (∀ r : Fin n, a ≤ r.val ∧ r.val < a+k ↔
                         b ≤ (p r).val ∧ (p r).val < b+k)

def desc {n : ℕ} (p : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun r : Fin n =>
    ∃ q : Fin n, q.val = r.val+1 ∧ p q < p r).card

def enumerator (n : ℕ) : P :=
  ∑ p : Equiv.Perm (Fin n), if simple p then s^(desc p) * t^(desc p.symm) else 0

def basis (n i j : ℕ) : P :=
  (s*t)^i * (s+t)^j * (1+s*t)^(n-1-2*i-j)

def expansion (n : ℕ) (g : ℕ → ℕ → ℕ) : P :=
  ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
    if 2*i+j ≤ n-1 then (g i j : P) * basis n i j else 0

def Claim : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g

def Counterexample : Prop :=
  ∃ n : ℕ, 1 ≤ n ∧ ∀ g : ℕ → ℕ → ℕ, enumerator n ≠ expansion n g

theorem counterexample_iff : Counterexample ↔ ¬Claim := by
  constructor
  · rintro ⟨n, hn, bad⟩ good
    obtain ⟨g, hg⟩ := good n hn
    exact bad g hg
  · intro h
    by_contra hbad
    apply h
    intro n hn
    by_contra hnone
    exact hbad ⟨n, hn, fun g he => hnone ⟨g, he⟩⟩

#print Claim
#print Counterexample
#print axioms counterexample_iff
end
end SimpleTwoSided
