import G21Lift
import Examples

/-! Isolate the first possible coefficient by factoring out a power of X.
The same calculation applies before division and after either unit denominator. -/
namespace SimpleTwoSided.G21K
open G21 G21F PowerSeries
noncomputable section
local notation "p₃" => (MvPolynomial.X (0 : Fin 3) : G21.T)
local notation "y₃" => (MvPolynomial.X (1 : Fin 3) : G21.T)

/-- A gap and a specified coefficient. Nonvanishing is checked separately. -/
def Lead (n : ℕ) (F : Tri) (a : G21.T) : Prop :=
  (∀ k < n, coeff k F = 0) ∧ coeff n F = a

theorem strip (n : ℕ) (u : Tri) : coeff n (X^n*u) = constantCoeff u :=
  (congrArg (fun k ↦ coeff k (X^n*u)) (zero_add n).symm).trans
    ((coeff_X_pow_mul u n 0).trans (coeff_zero_eq_constantCoeff_apply u))

theorem factor {n : ℕ} {F : Tri} {a : G21.T} (h : Lead n F a) :
    ∃ u : Tri, F = X^n*u ∧ constantCoeff u = a :=
  let ⟨u, hu⟩ := X_pow_dvd_iff.mpr h.1
  ⟨u, hu, (strip n u).symm.trans ((congrArg (coeff n) hu.symm).trans h.2)⟩

theorem of_factor (n : ℕ) (u : Tri) : Lead n (X^n*u) (constantCoeff u) :=
  ⟨X_pow_dvd_iff.mp (dvd_mul_right _ _), strip n u⟩

theorem fourth : coeff 4 G = p₃*y₃ :=
  subst3_injective 3 (grade_G.minus_one 4)
    ((MvPolynomial.isWeightedHomogeneous_X ℚ wt (0 : Fin 3)).mul
      (MvPolynomial.isWeightedHomogeneous_X ℚ wt (1 : Fin 3)))
    ((coeff_ev 4 G).symm.trans ((congrArg (coeff 4) ev_G).trans
      (Examples.s4.trans (by simp [subst3]))))

theorem low_part (i : Fin 3) (k : ℕ) (hk : k < 4) : coeff k (part i G) = 0 :=
  (coeff_part k i G).trans ((congrArg (MvPolynomial.pderiv i) (fits_G.low k hk)).trans
    (map_zero _))

theorem leadP : Lead 4 (gp G) y₃ :=
  ⟨low_part 0, by simp [gp, fourth, MvPolynomial.pderiv_X]⟩

theorem leadT : Lead 4 (gt G) p₃ :=
  ⟨fun k hk ↦ (map_add (coeff k) _ _).trans
    ((congrArg₂ (· + ·) (low_part 1 k hk) (low_part 2 k hk)).trans (zero_add _)),
    by simp [gt, fourth, MvPolynomial.pderiv_X]⟩

/-- The part of a cross term supplied by one displayed quadratic summand. -/
def cross₂ (b D I : Tri) : Tri := var3 0 * X^2 * (b*X^2*D) * I

theorem cross_factor (b u I : Tri) :
    cross₂ b (X^4*u) I = X^8 * (var3 0 * b * u * I) :=
  show var3 0 * X^2 * (b*X^2*(X^4*u)) * I = _ from by ring

theorem cross_lead (b : Tri) {D I : Tri} {a : G21.T} (h : Lead 4 D a)
    (hi : constantCoeff I = 1) :
    Lead 8 (cross₂ b D I) (p₃ * constantCoeff b * a) :=
  let ⟨u, hu, ha⟩ := factor h
  (congrArg (fun F ↦ cross₂ b F I) hu |>.trans (cross_factor b u I)).symm ▸
    (by simpa [var3, ha, hi] using of_factor 8 (var3 0 * b * u * I))

theorem inv_one_at_zero (F : Tri) : constantCoeff (invOfUnit F 1) = 1 :=
  (constantCoeff_invOfUnit F 1).trans (congrArg (fun w : G21.Tˣ ↦ (w : G21.T)) inv_one)

end
end SimpleTwoSided.G21K
