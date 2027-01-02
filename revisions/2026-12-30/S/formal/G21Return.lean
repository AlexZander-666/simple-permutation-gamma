import G21Lift

/-! Close the signed-row argument by identifying coefficients before
evaluation. The induction does not invoke match_full or small_pos. -/
namespace SimpleTwoSided.G21F
open G21 Formal Formal.G21L3 PowerSeries
noncomputable section

def RowOK (n : ℕ) : Prop := ∀ i j, 2*i+j ≤ n-1 → 0 ≤ gammaZ n i j

theorem signed_to_pos {n : ℕ} (h : 4 ≤ n → RowOK n) : Pos (n-1) (small n) := by
  rw [small]
  split
  next hn =>
    rw [enum_signed, Bridge.ratExpansion]
    apply Pos.sum
    intro i _
    apply Pos.sum
    intro j _
    split
    next hij =>
      rw [Bridge.lift_basis, Nat.add_sub_cancel]
      have hr : 0 ≤ castZ (gammaZ n) i j := by
        unfold castZ
        exact_mod_cast h hn i j hij
      have e := Pos.term i j (n-1-2*i-j) _ hr
      rw [show 2*i+j+(n-1-2*i-j) = n-1 by omega] at e
      exact e
    next => exact Pos.zero _
  next => exact Pos.zero _

theorem linear_lift (k : ℕ) (hs : Earlier (k+1)) :
    ∃ f : G21.T, MvPolynomial.IsWeightedHomogeneous wt f k ∧
      subst3 f = linear k (small k) ∧ Nonneg3 f := by
  have h := Bridge.linear_small k (hs k (Nat.lt_succ_self k))
  obtain ⟨a, _, e⟩ := Bridge.cone h
  have he := (eval_pack k a).trans e.symm
  exact ⟨pack k a, pack_weight k a, he, nonneg_of_pos (pack_weight k a) (he.symm ▸ h)⟩

/-- In the right-hand side only, S and G are cut before differentiation. -/
theorem row_identity (k : ℕ) {f : G21.T} (hw : MvPolynomial.IsWeightedHomogeneous wt f k)
    (he : subst3 f = linear k (small k)) :
    coeff (k+1) G = f + coeff (k+1) (quot3 (trunc (k+1) G)) := by
  apply subst3_injective k (grade_G.minus_one (k+1))
    (hw.add ((grade_quot (grade_G.cut (k+1))).minus_one (k+1)))
  rw [← coeff_ev, ev_G, map_add, he, ← coeff_ev,
    independent_cut (k+1) (k+1) (by omega), map_add, coeff_B,
    ← Agree.cut_eq (k+1) S k (by omega), coeff_S]

theorem row_positive (k : ℕ) (hs : Earlier (k+1)) : Nonneg3 (coeff (k+1) G) := by
  obtain ⟨f, hw, he, hf⟩ := linear_lift k hs
  rw [row_identity k hw he]
  intro m
  rw [MvPolynomial.coeff_add]
  exact add_nonneg (hf m) (quotient_nonneg hs (k+1) m)

theorem signed_induction (n : ℕ) : 4 ≤ n → RowOK n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i j hij
    have hs : Earlier n := fun m hm ↦ signed_to_pos (ih m hm)
    cases n with
    | zero => omega
    | succ k =>
      have e := row_positive k hs (triple (k+1-1) i j)
      rw [gamma_row hn hij] at e
      exact_mod_cast e

/-- The natural coefficients are the signed entries themselves on the triangle. -/
theorem actual_expansion (n : ℕ) (hn : 4 ≤ n) :
    enumerator n = expansion n (fun i j ↦ (gammaZ n i j).toNat) := by
  apply Bridge.lift_injective
  change enumQ n = _
  rw [enum_signed, Bridge.lift_expansion, Bridge.ratExpansion,
    Nat.sub_add_cancel (show 1 ≤ n by omega)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hij : 2*i+j ≤ n-1
  · have he : castZ (gammaZ n) i j = ((gammaZ n i j).toNat : ℚ) := by
      rw [castZ, ← Int.cast_natCast, Int.toNat_of_nonneg (signed_induction n hn i j hij)]
    rw [if_pos hij, if_pos hij, he, map_natCast, Bridge.lift_basis]
  · rw [if_neg hij, if_neg hij]

theorem claim_from_rows : Claim :=
  fun n hn ↦ if h : 4 ≤ n then ⟨_, actual_expansion n h⟩
    else Bridge.small_cases n hn (Nat.lt_of_not_ge h)

end
end SimpleTwoSided.G21F
