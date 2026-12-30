import PositiveRhs

namespace SimpleTwoSided
namespace Formal
noncomputable section
open PowerSeries

/-- Nonnegative coefficients for the entire triangular recurrence.
    U is the remainder after both constant mixed contributions are absorbed.
    Z restores these contributions, and S then restores the linear part. -/
theorem all_coeff (n : ℕ) :
    Gr ((n:ℤ)+(-1)) (coeff n U) ∧
    Gr ((n:ℤ)+(-1)) (coeff n Z) ∧
    Gr ((n:ℤ)+(-1)) (coeff n S) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs : ∀ m < n, Pos (m-1) (small m) := by
      intro m hm
      rw [← coeff_S, show m-1 = ((m:ℤ)+(-1)).toNat by omega]
      exact (ih m hm).2.2.1
    have hu : Gr ((n:ℤ)+(-1)) (coeff n U) := by
      have hmatch := (approx_rhs hs).trans (rhs_cut n)
      rw [hmatch n (Nat.lt_succ_self n)]
      exact gp_rhs (GP_cut (fun k hk => (ih k hk).1))
        (GP_cut (fun k hk => (ih k hk).2.2))
        (GP_cut (fun k hk => (ih k hk).2.1)) n
    have hz : Gr ((n:ℤ)+(-1)) (coeff n Z) := by
      have he : Z = U + Y := (sub_add_cancel Z Y).symm
      rw [he, map_add]
      exact hu.add (gp_Y n)
    have hb : Gr ((n:ℤ)+(-1)) (coeff n (B S)) := by
      cases n with
      | zero => rw [coeff_zero_eq_constantCoeff_apply, B_zero]; exact Gr.zero _
      | succ k =>
        rw [coeff_B, coeff_S, show ((k+1:ℕ):ℤ)+(-1) = (k:ℤ) by omega]
        exact Gr.ofPos (Bridge.linear_small k (hs k (Nat.lt_succ_self k)))
    refine ⟨hu,hz,?_⟩
    have he : S = Z+B S := (sub_add_cancel S (B S)).symm
    rw [he, map_add]
    exact hz.add hb

theorem positive (n : ℕ) (hn : 4 ≤ n) : Pos (n-1) (enumQ n) := by
  have h := (all_coeff n).2.2.1
  rw [coeff_S, small, if_pos hn, show ((n:ℤ)+(-1)).toNat = n-1 by omega] at h
  exact h

end
end Formal

/-- The two-sided gamma conjecture for simple permutations, in the unmodified
    natural-number polynomial statement of Claim.lean. -/
theorem simple_two_sided : Claim := by
  intro n hn
  by_cases h : 4 ≤ n
  · exact Bridge.integral n hn (Formal.positive n h)
  · exact Bridge.small_cases n hn (Nat.lt_of_not_ge h)

#print axioms simple_two_sided
end SimpleTwoSided
