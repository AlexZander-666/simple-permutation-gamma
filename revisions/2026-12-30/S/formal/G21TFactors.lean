import G21TParts

/-! Identify the individual factors in the two nonlinear rows. -/
namespace SimpleTwoSided.G21T
open G21 G21F PowerSeries
noncomputable section
local notation "P₃" => (MvPolynomial.X 0 : G21.T)
local notation "Y₃" => (MvPolynomial.X 1 : G21.T)
local notation "Z₃" => (MvPolynomial.X 2 : G21.T)

theorem g_four : coeff 4 G = P₃*Y₃ :=
  subst3_injective 3 (grade_G.minus_one 4)
    ((MvPolynomial.isWeightedHomogeneous_X ℚ wt 0).mul
      (MvPolynomial.isWeightedHomogeneous_X ℚ wt 1))
    ((coeff_ev 4 G).symm.trans ((congrArg (coeff 4) ev_G).trans
      (Examples.s4.trans (by simp [subst3]))))

theorem derivatives_four : coeff 4 (gp G) = Y₃ ∧ coeff 4 (gt G) = P₃ := by
  simp [gp, gt, g_four,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 1),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 0),
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 3) ≠ 2),
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 3) ≠ 2)]

theorem inv_zero : constantCoeff (invOfUnit cc 1) = 1 :=
  (constantCoeff_invOfUnit cc 1).trans (congrArg (fun w : G21.Tˣ => (w : G21.T)) inv_one)

theorem k_constants :
    constantCoeff (kk₁ * invOfUnit cc 1) = Y₃*Z₃ + 4*P₃ ∧
    constantCoeff (kk₂ * invOfUnit cc 1) = 2*(Z₃ + Y₃) := by
  simp [kk₁, kk₂, var3, map_ofNat]

theorem first_cross :
    coeff 6 crossPart = P₃ * (constantCoeff (kk₁ * invOfUnit cc 1) * coeff 4 (gp G) +
      constantCoeff (kk₂ * invOfUnit cc 1) * coeff 4 (gt G)) := by
  simp only [cross_row, cols_poly, k_constants.1, k_constants.2,
    derivatives_four.1, derivatives_four.2, map_one, map_ofNat]
  ring

theorem inv_one_coeff : coeff 1 (invOfUnit cc 1) = 0 :=
  subst3_injective 1 (grade_cc.inv.at_row 1) (MvPolynomial.isWeightedHomogeneous_zero _ _ _)
    (by rw [← coeff_ev, ev_invC, map_zero, show Formal.G21L3.invC = Examples.invDen from rfl,
      Examples.inv1])

theorem inv_two_coeff : coeff 2 (invOfUnit cc 1) = 4*P₃ :=
  have h : MvPolynomial.IsWeightedHomogeneous wt (4*P₃) 2 := by
    simpa only [map_ofNat, show wt 0 = 2 from rfl] using (MvPolynomial.isWeightedHomogeneous_X ℚ wt 0).C_mul 4
  subst3_injective 2 (grade_cc.inv.at_row 2) h
    ((coeff_ev 2 _).symm.trans ((congrArg (coeff 2) ev_invC).trans
      (Examples.inv2.trans (by simp [subst3]))))

theorem rational_sources :
    coeff 6 rationalPart =
      P₃^2*Z₃ * constantCoeff (invOfUnit cc 1) +
      4*P₃^2 * coeff 1 (invOfUnit cc 1) + P₃*Y₃ * coeff 2 (invOfUnit cc 1) := by
  simp only [rational_row, cols_poly, map_zero, map_one, map_ofNat, inv_zero,
    inv_one_coeff, inv_two_coeff]
  ring

end
end SimpleTwoSided.G21T
