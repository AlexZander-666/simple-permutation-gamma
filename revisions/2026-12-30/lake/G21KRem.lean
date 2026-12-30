import G21Lift

/-! Equation (18) before evaluation. The old ring identities are universal;
we instantiate them in the power series ring on three independent variables. -/
namespace SimpleTwoSided.G21K
open G21 G21F Formal Formal.G21L3 PowerSeries
noncomputable section
local notation "p₀" => var3 0
local notation "y₀" => var3 1
local notation "z₀" => var3 2

def c₁ : Tri := y₀*z₀+4*p₀
def c₂ : Tri := 2*(z₀+y₀)
def b₁ : Tri := p₀*(2*z₀^2+y₀*z₀-4*p₀)
def b₂ : Tri := 2*p₀*z₀+y₀*z₀^2-2*p₀*y₀
def d₁ : Tri := 2*p₀*z₀^2+5*p₀*y₀*z₀+12*p₀^2
def d₂ : Tri := 10*p₀*z₀+y₀*z₀^2+6*p₀*y₀
def r₁ : Tri := 4*p₀*(y₀+z₀)*X+d₁*X^2+c₁*(2*p₀*z₀*X^3+p₀^2*X^4)
def r₂ : Tri := 2*(4*p₀+y₀*z₀)*X+d₂*X^2+c₂*(2*p₀*z₀*X^3+p₀^2*X^4)

theorem shape₁ : kk₁ = c₁ + 4*p₀*(y₀+z₀)*X + b₁*X^2 := rfl
theorem shape₂ : kk₂ = c₂ + 2*(4*p₀+y₀*z₀)*X + b₂*X^2 := rfl

theorem remainder₁ : kk₁ - c₁*cc = r₁ := Kernel.absorb_one p₀ y₀ z₀ X
theorem remainder₂ : kk₂ - c₂*cc = r₂ := Kernel.absorb_two p₀ y₀ z₀ X

theorem grade_c₁ : Grade 2 c₁ := (grade_y.mul grade_z).add (Grade.four.mul grade_p)
theorem grade_c₂ : Grade 1 c₂ := Grade.two.mul (grade_z.add grade_y)

theorem ev_c₁ : ev c₁ = k1 := by simp only [c₁, k1, map_add, map_mul, map_ofNat, ep, ey, ez]
theorem ev_c₂ : ev c₂ = k2 := by simp only [c₂, k2, map_add, map_mul, map_ofNat, ey, ez]

theorem ev_r₁ : ev r₁ = rem1 :=
  (congrArg ev remainder₁.symm).trans ((map_sub ev _ _).trans
    ((congrArg₂ (· - ·) ev_kk₁ ((map_mul ev _ _).trans
      (congrArg₂ (· * ·) ev_c₁ ev_cc))).trans absorb₁))

theorem ev_r₂ : ev r₂ = rem2 :=
  (congrArg ev remainder₂.symm).trans ((map_sub ev _ _).trans
    ((congrArg₂ (· - ·) ev_kk₂ ((map_mul ev _ _).trans
      (congrArg₂ (· * ·) ev_c₂ ev_cc))).trans absorb₂))

theorem rem₁_nonneg (n : ℕ) : Nonneg3 (coeff n r₁) :=
  Grade.lift_nonneg (a := 2) (remainder₁ ▸ grade_kk₁.sub (grade_c₁.mul grade_cc))
    (ev_r₁.symm ▸ gp_rem1) n

theorem rem₂_nonneg (n : ℕ) : Nonneg3 (coeff n r₂) :=
  Grade.lift_nonneg (a := 1) (remainder₂ ▸ grade_kk₂.sub (grade_c₂.mul grade_cc))
    (ev_r₂.symm ▸ gp_rem2) n

theorem inv_nonneg (n : ℕ) : Nonneg3 (coeff n (invOfUnit cc 1)) :=
  grade_cc.inv.lift_nonneg (ev_invC.symm ▸ gp_invC) n

theorem div₁_nonneg (n : ℕ) : Nonneg3 (coeff n (kk₁ * invOfUnit cc 1)) :=
  (grade_kk₁.mul grade_cc.inv).lift_nonneg
    (((map_mul ev _ _).trans (congrArg₂ (· * ·) ev_kk₁ ev_invC)).symm ▸ gp_K₁_div) n

theorem div₂_nonneg (n : ℕ) : Nonneg3 (coeff n (kk₂ * invOfUnit cc 1)) :=
  (grade_kk₂.mul grade_cc.inv).lift_nonneg
    (((map_mul ev _ _).trans (congrArg₂ (· * ·) ev_kk₂ ev_invC)).symm ▸ gp_K₂_div) n

theorem split_div {K c r : Tri} (h : K - c*cc = r) :
    K * invOfUnit cc 1 = c + r * invOfUnit cc 1 := by
  linear_combination invOfUnit cc 1 * h + c * cc_unit

theorem div₁ : kk₁ * invOfUnit cc 1 = c₁ + r₁ * invOfUnit cc 1 := split_div remainder₁
theorem div₂ : kk₂ * invOfUnit cc 1 = c₂ + r₂ * invOfUnit cc 1 := split_div remainder₂

theorem repair₁ : b₁ + 4*p₀*c₁ = d₁ :=
  show p₀*(2*z₀^2+y₀*z₀-4*p₀)+4*p₀*(y₀*z₀+4*p₀) =
    2*p₀*z₀^2+5*p₀*y₀*z₀+12*p₀^2 from by ring

theorem repair₂ : b₂ + 4*p₀*c₂ = d₂ :=
  show 2*p₀*z₀+y₀*z₀^2-2*p₀*y₀+4*p₀*(2*(z₀+y₀)) =
    10*p₀*z₀+y₀*z₀^2+6*p₀*y₀ from by ring

end
end SimpleTwoSided.G21K
