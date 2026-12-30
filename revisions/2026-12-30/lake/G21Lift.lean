import G21Eval

/-! Lift the coefficient identities, including geometric summation, back
to independent variables. This works coefficient by coefficient in a fixed
weight, never by global injectivity of evaluation. -/
namespace SimpleTwoSided.G21F
open G21 Formal Formal.G21L3 PowerSeries
noncomputable section

theorem Grade.at_row {a : ℤ} {F : Tri} (h : Grade a F) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt (coeff n F) ((n : ℤ)+a).toNat := by
  intro m hm
  have e := h n hm
  rw [cast_weight] at e
  omega

theorem Grade.minus_one {F : Tri} (h : Grade (-1) F) (n : ℕ) :
    MvPolynomial.IsWeightedHomogeneous wt (coeff n F) (n-1) := by
  simpa only [show ((n : ℤ)+(-1)).toNat = n-1 by omega] using h.at_row n

namespace Fits
variable {F : Tri} (h : Fits F)
include h

theorem starts : Starts 4 (ev F) := by
  intro k hk
  rw [coeff_ev, h.low k hk, map_zero]

theorem order (w : Grade (-1) F) (q k : ℕ) (hk : k < 4+3*q) :
    coeff k (term F q) = 0 := by
  apply subst3_injective (k-1) ((grade_term w q).minus_one k)
    (MvPolynomial.isWeightedHomogeneous_zero _ _ _)
  rw [← coeff_ev, h.ev_term, map_zero]
  exact term_start h.starts q k hk

theorem geom (w : Grade (-1) F) (k : ℕ) :
    coeff k (quot3 F) = ∑ q ∈ Finset.range (count k), coeff k (term F q) := by
  apply subst3_injective (k-1) ((grade_quot w).minus_one k)
    (MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun q _ ↦ (grade_term w q).minus_one k)
  rw [← coeff_ev, h.ev_quot, quotient_geom h.starts, map_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [← coeff_ev, h.ev_term]

end Fits

theorem term_unchanged (n q k : ℕ) (hk : k < n+2) :
    coeff k (term G q) = coeff k (term (trunc n G) q) := by
  apply subst3_injective (k-1) ((grade_term grade_G q).minus_one k)
    ((grade_term (grade_G.cut n) q).minus_one k)
  rw [← coeff_ev, ← coeff_ev, fits_G.ev_term, (fits_trunc n).ev_term, ev_trunc, ev_G]
  exact term_cut n q k hk

theorem quotient_unchanged (n k : ℕ) (hk : k < n+2) :
    coeff k (quot3 G) = coeff k (quot3 (trunc n G)) := by
  rw [fits_G.geom grade_G, (fits_trunc n).geom (grade_G.cut n)]
  exact Finset.sum_congr rfl fun q _ ↦ term_unchanged n q k hk

def Nonneg3 (f : G21.T) : Prop := ∀ m, 0 ≤ MvPolynomial.coeff m f

theorem nonneg_of_pos {k : ℕ} {f : G21.T} (hw : MvPolynomial.IsWeightedHomogeneous wt f k)
    (h : Pos k (subst3 f)) : Nonneg3 f := by
  obtain ⟨a, ha, he⟩ := Bridge.cone h
  have he' : Bridge.ratExpansion k (read3 k f) = Bridge.ratExpansion k a :=
    (eval_pack _ _).symm.trans ((congrArg subst3 (pack_read hw)).trans he)
  intro m
  by_cases hm : MvPolynomial.coeff m f = 0
  · exact hm.ge
  have hw' := hw hm
  have hv := (weight3 m).symm.trans hw'
  have e := rat_unique he' (m 0) (m 1) (by omega)
  rw [read3, ← (triple_eq hw').mpr ⟨rfl, rfl⟩] at e
  exact (ha _ _).trans e.ge

theorem Grade.lift_nonneg {a : ℤ} {F : Tri} (w : Grade a F) (h : GP a (ev F)) (k : ℕ) :
    Nonneg3 (coeff k F) := by
  apply nonneg_of_pos (w.at_row k)
  rw [← coeff_ev]
  exact (h k).1

/-- At the induction step, the derivative terms are actual independent
polynomials, identified using the two-component uniqueness result. -/
theorem truncated_positive {n : ℕ} (hs : Earlier n) (k : ℕ) :
    Nonneg3 (coeff k (gp (trunc n G))) ∧ Nonneg3 (coeff k (gt (trunc n G))) ∧
    Nonneg3 (coeff k (derivative G21.T (trunc n G))) ∧
    Nonneg3 (coeff k (qq (trunc n G))) := by
  have hp : GP (-3) (ev (gp (trunc n G))) := by
    rw [(match_trunc hs).1]
    exact GP_cut fun j _ ↦ gp_jp j
  have ht : GP (-2) (ev (gt (trunc n G))) := by
    rw [(match_trunc hs).2]
    exact GP_cut fun j _ ↦ gp_jt j
  have hw := grade_G.cut n
  refine ⟨hw.p.lift_nonneg hp k, hw.t.lift_nonneg ht k, hw.deriv.lift_nonneg ?_ k,
    (grade_qq hw).lift_nonneg ?_ k⟩
  · rw [match_x_trunc]
    exact (gp_cut_S hs).deriv
  · rw [ev_qq]
    exact gp_quad hp ht

theorem term_nonneg {n : ℕ} (hs : Earlier n) (q k : ℕ) :
    Nonneg3 (coeff k (term (trunc n G) q)) := by
  apply (grade_term (grade_G.cut n) q).lift_nonneg
  rw [(fits_trunc n).ev_term, ev_trunc, ev_G]
  exact gp_term_cut hs q

theorem quotient_nonneg {n : ℕ} (hs : Earlier n) (k : ℕ) :
    Nonneg3 (coeff k (quot3 (trunc n G))) := by
  rw [(fits_trunc n).geom (grade_G.cut n)]
  intro m
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun q _ ↦ term_nonneg hs q k m

end
end SimpleTwoSided.G21F
