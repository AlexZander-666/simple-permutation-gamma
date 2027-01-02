import G21Return
import Examples

/-! Explicit coordinates in the three columns of the length-six table. -/
namespace SimpleTwoSided.G21T
open G21
noncomputable section
open MvPolynomial

def cols (a b c : ℚ) : T :=
  monomial (triple 5 1 2) a + monomial (triple 5 2 0) b + monomial (triple 5 2 1) c

theorem col_wt {i j : ℕ} (h : 2*i+j ≤ 5) : Finsupp.weight wt (triple 5 i j) = 5 := by
  simpa [weight3, triple, Nat.sub_sub] using Nat.add_sub_of_le h

theorem cols_wt (a b c : ℚ) : IsWeightedHomogeneous wt (cols a b c) 5 :=
  ((isWeightedHomogeneous_monomial wt (triple 5 1 2) a (col_wt (by decide))).add
    (isWeightedHomogeneous_monomial wt (triple 5 2 0) b (col_wt (by decide)))).add
    (isWeightedHomogeneous_monomial wt (triple 5 2 1) c (col_wt (by decide)))

theorem triple_test {u v : ℕ} (h : 2*u+v ≤ 5) (i j : ℕ) :
    triple 5 u v = triple 5 i j ↔ i=u ∧ j=v :=
  (triple_eq (col_wt h)).trans (by simp [triple])

/-- This also gives zero at every unlisted pair. -/
theorem read_cols (a b c : ℚ) (i j : ℕ) : read3 5 (cols a b c) i j =
    (if i=1 ∧ j=2 then a else 0) + (if i=2 ∧ j=0 then b else 0) +
    (if i=2 ∧ j=1 then c else 0) := by
  simp only [read3, cols, coeff_add, coeff_monomial,
    triple_test (u:=1) (v:=2) (by decide),
    triple_test (u:=2) (v:=0) (by decide),
    triple_test (u:=2) (v:=1) (by decide)]

local notation "P₃" => (X 0 : T)
local notation "Y₃" => (X 1 : T)
local notation "Z₃" => (X 2 : T)

theorem cols_poly (a b c : ℚ) : cols a b c =
    C a * (P₃*Y₃^2*Z₃) + C b * (P₃^2*Z₃) + C c * (P₃^2*Y₃) := by
  simp [cols, monomial3, triple]

theorem subst_cols (a b c : ℚ) : subst3 (cols a b c) =
    C a * (p*y^2*z) + C b * (p^2*z) + C c * (p^2*y) := by
  simp [cols_poly, subst3]

theorem sum_cols :
    cols 0 2 4 + (cols 0 1 4 + cols 1 2 6) = cols 1 5 14 := by
  simp [cols_poly, map_ofNat]
  ring

end
end SimpleTwoSided.G21T
