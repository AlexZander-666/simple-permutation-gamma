import G21Table
import G21Match

/-! Compare the manuscript's independent numerator, ratio and quotient
with the archived evaluated recurrence, both before and after truncation. -/
namespace SimpleTwoSided.G21F
open G21 Formal Formal.G21L3 PowerSeries
noncomputable section

@[simp] theorem ep : ev (var3 0) = C p := by simp [ev, var3, subst3]
@[simp] theorem ey : ev (var3 1) = C y := by simp [ev, var3, subst3]
@[simp] theorem ez : ev (var3 2) = C z := by simp [ev, var3, subst3]
@[simp] theorem ex : ev X = X := map_X _

theorem ev_aa : ev aa = A := by
  simp only [aa, map_add, map_one, map_mul, map_pow, ez, ep, ex, A, z]
  ring

theorem ev_cc : ev cc = den := by
  simp only [cc, map_sub, map_mul, map_pow, map_one, map_ofNat, ez, ep, ex, den]

theorem ev_kk₁ : ev kk₁ = K₁ := by
  simp only [kk₁, K₁, map_add, map_sub, map_mul, map_pow, map_ofNat, ez, ep, ey, ex]

theorem ev_kk₂ : ev kk₂ = K₂ := by
  simp only [kk₂, K₂, map_add, map_sub, map_mul, map_pow, map_ofNat, ez, ep, ey, ex]

theorem ev_qq (F : Tri) : ev (qq F) = quad (ev (gp F)) (ev (gt F)) := by
  simp only [qq, quad, k1, map_add, map_mul, map_pow, map_ofNat, ez, ep, ey]

theorem ev_sq : ev (qq G) = sq := by
  rw [ev_qq, match_full.1, match_full.2]
  rfl

/-- Neither jet identity requires coefficient positivity. -/
structure Fits (F : Tri) : Prop where
  left : L 0 u (ev F) = jet u v (ev (gp F)) (ev (gt F))
  right : L 1 v (ev F) = jet v u (ev (gp F)) (ev (gt F))
  low : ∀ k < 4, coeff k F = 0

theorem fits_G : Fits G := by
  constructor
  · rw [ev_G]; exact signed_jets.1
  · rw [ev_G]; exact signed_jets.2
  · intro k hk
    rw [row, if_neg (Nat.not_le_of_gt hk)]

theorem fits_trunc (n : ℕ) : Fits (trunc n G) := by
  constructor
  · rw [ev_trunc, ev_G]; exact (jets_trunc n).1
  · rw [ev_trunc, ev_G]; exact (jets_trunc n).2
  · intro k hk
    simp [trunc, fits_G.low k hk]

theorem cc_unit : cc * invOfUnit cc 1 = 1 := mul_invOfUnit _ _ (by simp [cc])

theorem ev_inv {F : Tri} (h : constantCoeff F = 1) :
    ev (invOfUnit F 1) = invOfUnit (ev F) 1 := by
  have he : constantCoeff (ev F) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_ev, coeff_zero_eq_constantCoeff_apply,
      h, map_one]
  have e := congrArg ev (invOfUnit_mul F 1 h)
  rw [map_mul, map_one] at e
  rw [← one_mul (invOfUnit (ev F) 1), ← e, mul_assoc, mul_invOfUnit (ev F) 1 he, mul_one]

theorem ev_invC : ev (invOfUnit cc 1) = invC := by
  rw [ev_inv (by simp [cc]), ev_cc, invC]

theorem ev_dd (F : Tri) : ev (dd F) = divisor (ev F) := by
  rw [dd, map_sub, map_mul, map_pow, ev_aa, ev_cc, ev_dx, divisor]

theorem ev_rr (F : Tri) : ev (rr F) = ratio (ev F) := by
  rw [rr, map_mul, map_mul, map_pow, ev_aa, ev_dx, ev_invC, ratio]

namespace Fits
variable {F : Tri} (h : Fits F)
include h

theorem dd_zero : constantCoeff (dd F) = 1 := by
  have e : constantCoeff (derivative G21.T F) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_derivative, h.low 1 (by decide), zero_mul]
  simp [dd, cc, e]

theorem dd_unit : dd F * invOfUnit (dd F) 1 = 1 :=
  mul_invOfUnit _ _ h.dd_zero

theorem ev_nn : ev (nn F) = num (ev F) := by
  rw [num, h.left, h.right, quad_jet, mix_jet]
  simp only [nn, map_add, map_mul, map_pow, map_ofNat, ep, ez, ey, ex, ev_aa,
    ev_dx, ev_kk₁, ev_kk₂, ev_qq, base0, base1]

theorem ev_term (q : ℕ) : ev (term F q) = summand (ev F) q := by
  rw [term, map_mul, map_mul, map_pow, h.ev_nn, ev_invC, ev_rr, summand, first]

theorem ev_quot : ev (quot3 F) = quotient (ev F) := by
  rw [quot3, map_mul, h.ev_nn, ev_inv h.dd_zero, ev_dd, quotient]

end Fits

theorem independent_master : S = B S + ev (quot3 G) := by
  rw [fits_G.ev_quot, ev_G]
  exact master

theorem independent_cut (n : ℕ) :
    Agree (n+1) S (B (cut n S) + ev (quot3 (trunc n G))) := by
  rw [(fits_trunc n).ev_quot, ev_trunc, ev_G]
  exact master_cut n

end
end SimpleTwoSided.G21F
