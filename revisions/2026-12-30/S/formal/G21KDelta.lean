import G21KEight

/-! Compare the actual quotient with exactly one or both K-polynomials
shortened to their linear part. All other summands and the denominator stay fixed. -/
namespace SimpleTwoSided.G21K
open G21 G21F PowerSeries
noncomputable section
local notation "p₀" => var3 0
local notation "y₀" => var3 1
local notation "z₀" => var3 2

def lin₁ : Tri := c₁ + 4*p₀*(y₀+z₀)*X
def lin₂ : Tri := c₂ + 2*(4*p₀+y₀*z₀)*X

def withK (K L : Tri) : Tri :=
  (p₀*X^4*(y₀+4*p₀*X+p₀*z₀*X^2) +
   p₀*X^4*(z₀+4*p₀*X+p₀*z₀*X^2)*derivative G21.T G +
   p₀*X^2*(K*gp G+L*gt G) + p₀*aa^2*qq G) * invOfUnit (dd G) 1

theorem actual : quot3 G = withK kk₁ kk₂ := rfl

theorem difference (K L b d : Tri) :
    withK (K+b*X^2) (L+d*X^2) - withK K L =
    cross₂ b (gp G) (invOfUnit (dd G) 1) + cross₂ d (gt G) (invOfUnit (dd G) 1) := by
  unfold withK cross₂
  ring

theorem both : First8 (quot3 G - withK lin₁ lin₂) (raw₁ + raw₂) :=
  (difference lin₁ lin₂ b₁ b₂).symm ▸ raw_sum (inv_one_at_zero (dd G))

theorem delta₁ : quot3 G - withK lin₁ kk₂ = cross₂ b₁ (gp G) (invOfUnit (dd G) 1) := by
  simpa only [actual, shape₁, lin₁, zero_mul, mul_zero, add_zero, cross₂] using difference lin₁ kk₂ b₁ 0

theorem delta₂ : quot3 G - withK kk₁ lin₂ = cross₂ b₂ (gt G) (invOfUnit (dd G) 1) := by
  simpa only [actual, shape₂, lin₂, zero_mul, mul_zero, add_zero, zero_add, cross₂] using
    difference kk₁ lin₂ 0 b₂

theorem first₁ : First8 (quot3 G - withK lin₁ kk₂) raw₁ :=
  delta₁.symm ▸ raw_first₁ (inv_one_at_zero (dd G))

theorem first₂ : First8 (quot3 G - withK kk₁ lin₂) raw₂ :=
  delta₂.symm ▸ raw_first₂ (inv_one_at_zero (dd G))

theorem after_C :
    First8 (cross₂ d₁ (gp G) 1) paid₁ ∧ First8 (cross₂ d₂ (gt G) 1) paid₂ ∧
    First8 (cross₂ d₁ (gp G) 1 + cross₂ d₂ (gt G) 1) (paid₁ + paid₂) ∧
    Nonneg3 paid₁ ∧ Nonneg3 paid₂ :=
  ⟨paid_first₁ (map_one _), paid_first₂ (map_one _), paid_sum (map_one _), paid_nonneg⟩

end
end SimpleTwoSided.G21K
