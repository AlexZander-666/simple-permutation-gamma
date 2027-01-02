import G21KRem
import G21KLead

/-! Identify the literal coefficients (including the correction from division). -/
namespace SimpleTwoSided.G21K
open G21 G21F PowerSeries
noncomputable section

theorem at₀₁ : constantCoeff kk₁ = constantCoeff c₁ := by simp [shape₁]

theorem at₀₂ : constantCoeff kk₂ = constantCoeff c₂ := by simp [shape₂]

theorem at₂₁ : coeff 2 kk₁ = constantCoeff b₁ := by
  simp only [map_add (coeff 2), Nat.reduceEqDiff, ↓reduceIte, zero_add,
    coeff_zero_eq_constantCoeff_apply, shape₁, c₁, var3, coeff_succ_mul_X, coeff_mul_X_pow b₁ 2 0,
    ← map_ofNat (C (R := G21.T)) 4, ← map_mul (C (R := G21.T)),
    ← map_add (C (R := G21.T)), coeff_C]

theorem at₂₂ : coeff 2 kk₂ = constantCoeff b₂ := by
  simp only [map_add (coeff 2), Nat.reduceEqDiff, ↓reduceIte, zero_add,
    coeff_zero_eq_constantCoeff_apply, shape₂, c₂, var3, coeff_succ_mul_X, coeff_mul_X_pow b₂ 2 0,
    ← map_ofNat (C (R := G21.T)) 2, ← map_ofNat (C (R := G21.T)) 4,
    ← map_mul (C (R := G21.T)),
    ← map_add (C (R := G21.T)), coeff_C]

theorem cc_row₂ (F : Tri) : coeff 2 (F*cc) =
    coeff 2 F - constantCoeff (4 * var3 0 * F) := by
  simp [cc, mul_sub, ← mul_assoc F _ (X^_), coeff_mul_X_pow', mul_comm (constantCoeff F)]

theorem div_row₂ {K c b d : Tri} (h₀ : constantCoeff K = constantCoeff c)
    (h₂ : coeff 2 K = constantCoeff b) (h : b + 4 * var3 0 * c = d) :
    coeff 2 (K * invOfUnit cc 1) = constantCoeff d :=
  let F := K * invOfUnit cc 1
  have hf : F * cc = K := (mul_assoc K _ cc).trans
    ((congrArg (K * ·) ((mul_comm _ cc).trans cc_unit)).trans (mul_one K))
  have hz : constantCoeff F = constantCoeff c :=
    (map_mul constantCoeff K _).trans
      ((congrArg₂ (· * ·) h₀ (inv_one_at_zero cc)).trans (mul_one _))
  have he : coeff 2 F - constantCoeff (4 * var3 0 * F) = constantCoeff b :=
    (cc_row₂ F).symm.trans ((congrArg (coeff 2) hf).trans h₂)
  (sub_eq_iff_eq_add.mp he).trans (by simp only [← h, map_add, map_mul, hz])

theorem div_coeff₂_K₁ : coeff 2 (kk₁ * invOfUnit cc 1) = constantCoeff d₁ :=
  div_row₂ at₀₁ at₂₁ repair₁

theorem div_coeff₂_K₂ : coeff 2 (kk₂ * invOfUnit cc 1) = constantCoeff d₂ :=
  div_row₂ at₀₂ at₂₂ repair₂

theorem corrected_nonneg : Nonneg3 (constantCoeff d₁) ∧ Nonneg3 (constantCoeff d₂) :=
  ⟨div_coeff₂_K₁ ▸ div₁_nonneg 2, div_coeff₂_K₂ ▸ div₂_nonneg 2⟩

end
end SimpleTwoSided.G21K
