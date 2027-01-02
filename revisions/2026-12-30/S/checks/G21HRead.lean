import G21HTriangle
open SimpleTwoSided
example : ∀ n : ℕ, 1 ≤ n →
    ∃! f : {a : ℕ × ℕ // 2*a.1 + a.2 ≤ n-1} → ℕ,
      enumerator n = expansion n (G21H.extend (n := n) f) :=
  @G21H.triangle
#print G21H.Index
#print G21H.extend
#print G21H.restrict_expansion
#print G21H.triangle
#print axioms G21H.Index
#print axioms G21H.extend
#print axioms G21H.restrict_expansion
#print axioms G21H.triangle
