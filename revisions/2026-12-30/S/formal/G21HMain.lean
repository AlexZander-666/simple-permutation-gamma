import G21Return
import Basis

namespace SimpleTwoSided.G21H

/-- Equality is required exactly on the indices used by expansion. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n →
      ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g ∧
        ∀ h : ℕ → ℕ → ℕ, enumerator n = expansion n h →
          ∀ i j : ℕ, 2*i+j ≤ n-1 → h i j = g i j :=
  fun n hn => (G21F.claim_from_rows n hn).elim fun g hg =>
    ⟨g, hg, fun h hh => Basis.unique hn h g (hh.symm.trans hg)⟩

end SimpleTwoSided.G21H
