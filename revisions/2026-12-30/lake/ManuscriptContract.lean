import Paper
import Theorem

namespace SimpleTwoSided

/-- The two-sided gamma coefficients on the admissible triangle are unique. -/
def ManuscriptClaim : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃! f : {a : ℕ × ℕ // 2*a.1+a.2 ≤ n-1} → ℕ,
    enumerator n = expansion n (G21H.extend (n:=n) f)

example : ManuscriptClaim := Paper.triangle
example : ManuscriptClaim := G21H.triangle
example : Claim := simple_two_sided

end SimpleTwoSided
