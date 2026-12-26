import Theorem

/- These terms are elaborated against both the actual Claim and its recited
   polynomial equality. No extra hypothesis or local instance is supplied. -/
example : SimpleTwoSided.Claim := SimpleTwoSided.simple_two_sided
open SimpleTwoSided in
example : ∀ n : ℕ, 1 ≤ n →
    ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g :=
  SimpleTwoSided.simple_two_sided

open SimpleTwoSided in
theorem no_simple_counterexample : ¬ Counterexample :=
  fun h => (counterexample_iff.mp h) simple_two_sided

#print SimpleTwoSided.Claim
#print SimpleTwoSided.simple
#print SimpleTwoSided.desc
#print SimpleTwoSided.enumerator
#print SimpleTwoSided.expansion
#print SimpleTwoSided.basis
#check @SimpleTwoSided.simple_two_sided
#print axioms SimpleTwoSided.simple_two_sided
#print axioms no_simple_counterexample
