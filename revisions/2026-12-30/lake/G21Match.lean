import G21Deriv

/-! Identify the old choices only where their defining equations apply.
The unrestricted corollary is kept separate from the induction step. -/
namespace SimpleTwoSided.G21F
open G21 Formal Formal.G21L3 PowerSeries
noncomputable section

theorem jet_unique {a b c e : PS}
    (hs : jet u v a b = jet u v c e) (ht : jet v u a b = jet v u c e) :
    a = c ∧ b = e := by
  have both (n : ℕ) : coeff n a = coeff n c ∧ coeff n b = coeff n e := by
    have s := congrArg (coeff n) hs
    have t := congrArg (coeff n) ht
    simp only [jet, map_add (coeff n), coeff_C_mul] at s t
    have h := split_zero (f := coeff n a - coeff n c) (g := coeff n b - coeff n e)
      (by linear_combination -s) (by linear_combination -t)
    exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
  exact ⟨PowerSeries.ext fun n ↦ (both n).1, PowerSeries.ext fun n ↦ (both n).2⟩

theorem jets_trunc (n : ℕ) :
    L 0 u (cut n S) = jet u v (ev (gp (trunc n G))) (ev (gt (trunc n G))) ∧
    L 1 v (cut n S) = jet v u (ev (gp (trunc n G))) (ev (gt (trunc n G))) := by
  unfold gp
  rw [← cut_L, ← cut_L, signed_jets.1, signed_jets.2, jet_cut, jet_cut,
    gt_trunc, ev_trunc, gp, part_trunc, ev_trunc]
  exact ⟨rfl, rfl⟩

theorem match_trunc {n : ℕ} (hs : Earlier n) :
    ev (gp (trunc n G)) = cut n jp ∧ ev (gt (trunc n G)) = cut n jt :=
  jet_unique ((jets_trunc n).1.symm.trans (jet_match hs).1)
    ((jets_trunc n).2.symm.trans (jet_match hs).2)

theorem match_x_trunc (n : ℕ) :
    ev (derivative G21.T (trunc n G)) = dx (cut n S) := by
  rw [ev_dx, ev_trunc, ev_G]

/-- Compare a single coefficient. No positivity is needed at any other index. -/
theorem match_row {n : ℕ} (hn : Pos (n-1) (small n)) :
    subst3 (coeff n (gp G)) = coeff n jp ∧ subst3 (coeff n (gt G)) = coeff n jt := by
  have a := (congrArg (coeff n) signed_jets.1).symm.trans
    ((split_exists n).choose_spec.2.2 hn).1
  have b := (congrArg (coeff n) signed_jets.2).symm.trans
    ((split_exists n).choose_spec.2.2 hn).2
  simp only [jet, map_add (coeff n), coeff_C_mul, coeff_ev] at a b
  let w := (split_exists n).choose
  have h := split_zero (f := subst3 (coeff n (gp G)) - w.1)
    (g := subst3 (coeff n (gt G)) - w.2)
    (by dsimp [w]; linear_combination -a) (by dsimp [w]; linear_combination -b)
  rw [jp, jt, coeff_mk, coeff_mk]
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩

/-- This post-induction identification uses the independent evaluated recurrence. -/
theorem match_full : ev (gp G) = jp ∧ ev (gt G) = jt :=
  ⟨PowerSeries.ext fun n ↦ (coeff_ev n _).trans (match_row (small_pos n)).1,
   PowerSeries.ext fun n ↦ (coeff_ev n _).trans (match_row (small_pos n)).2⟩

/-- A single independent z already detects differentiating in the wrong ring. -/
theorem before_substitution :
    subst3 (MvPolynomial.pderiv 0 (MvPolynomial.X 2)) ≠
      MvPolynomial.pderiv 0 (subst3 (MvPolynomial.X 2)) := by
  simp [subst3, z, p, u, v, MvPolynomial.pderiv_X]
  exact (MvPolynomial.X_ne_zero 1).symm

end
end SimpleTwoSided.G21F
