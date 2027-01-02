import G21HMain
open SimpleTwoSided
-- A deliberate type mismatch. The manuscript does not require equality
-- of arbitrary extensions outside the triangle.
#check (show ∀ n : ℕ, 1 ≤ n →
    ∃ g : ℕ → ℕ → ℕ, enumerator n = expansion n g ∧
      ∀ h : ℕ → ℕ → ℕ, enumerator n = expansion n h → h = g
    from @G21H.main)
