import G21KCoeff

/-! The two signed contributions of (16) and their corrected counterparts
after extracting the quadratic coefficients of the quotients. -/
namespace SimpleTwoSided.G21K
open G21 G21F PowerSeries
noncomputable section
local notation "p₃" => (MvPolynomial.X (0 : Fin 3) : G21.T)
local notation "y₃" => (MvPolynomial.X (1 : Fin 3) : G21.T)
local notation "z₃" => (MvPolynomial.X (2 : Fin 3) : G21.T)

def raw₁ : G21.T := p₃ * (p₃*(2*z₃^2+y₃*z₃-4*p₃)) * y₃
def raw₂ : G21.T := p₃ * (2*p₃*z₃+y₃*z₃^2-2*p₃*y₃) * p₃
def paid₁ : G21.T := p₃ * (2*p₃*z₃^2+5*p₃*y₃*z₃+12*p₃^2) * y₃
def paid₂ : G21.T := p₃ * (10*p₃*z₃+y₃*z₃^2+6*p₃*y₃) * p₃

def First8 (F : Tri) (a : G21.T) : Prop := Lead 8 F a ∧ a ≠ 0

/-- A single point witnesses nonvanishing, never coefficientwise positivity. -/
def witness : G21.T →+* ℚ := MvPolynomial.eval ![1,1,2]

theorem values : witness raw₁ = 6 ∧ witness raw₂ = 6 ∧
    witness paid₁ = 30 ∧ witness paid₂ = 30 := by
  norm_num [witness, raw₁, raw₂, paid₁, paid₂,
    show (![1,1,2] : Fin 3 → ℚ) 2 = 2 from rfl]

theorem detected {a : G21.T} {r : ℚ} (h : witness a = r) (hr : r ≠ 0) : a ≠ 0 :=
  fun e ↦ hr (h.symm.trans ((congrArg witness e).trans (map_zero _)))

variable {I : Tri}

theorem raw_first₁ (hi : constantCoeff I = 1) :
    First8 (cross₂ b₁ (gp G) I) raw₁ :=
  ⟨by simpa [b₁, raw₁, var3, map_ofNat] using cross_lead b₁ leadP hi,
    detected values.1 (of_decide_eq_true rfl)⟩

theorem raw_first₂ (hi : constantCoeff I = 1) :
    First8 (cross₂ b₂ (gt G) I) raw₂ :=
  ⟨by simpa [b₂, raw₂, var3, map_ofNat] using cross_lead b₂ leadT hi,
    detected values.2.1 (of_decide_eq_true rfl)⟩

theorem paid_first₁ (hi : constantCoeff I = 1) :
    First8 (cross₂ d₁ (gp G) I) paid₁ :=
  ⟨by simpa [d₁, paid₁, var3, map_ofNat] using cross_lead d₁ leadP hi,
    detected values.2.2.1 (of_decide_eq_true rfl)⟩

theorem paid_first₂ (hi : constantCoeff I = 1) :
    First8 (cross₂ d₂ (gt G) I) paid₂ :=
  ⟨by simpa [d₂, paid₂, var3, map_ofNat] using cross_lead d₂ leadT hi,
    detected values.2.2.2 (of_decide_eq_true rfl)⟩

theorem first_sum {F H : Tri} {a b : G21.T} {r s : ℚ}
    (hf : First8 F a) (hh : First8 H b) (ha : witness a = r) (hb : witness b = s)
    (hne : r+s ≠ 0) : First8 (F+H) (a+b) :=
  ⟨⟨fun k hk ↦ (map_add (coeff k) F H).trans
      ((congrArg₂ (· + ·) (hf.1.1 k hk) (hh.1.1 k hk)).trans (zero_add _)),
    (map_add (coeff 8) F H).trans (congrArg₂ (· + ·) hf.1.2 hh.1.2)⟩,
    detected ((map_add witness a b).trans (congrArg₂ (· + ·) ha hb)) hne⟩

theorem sums_ne : (6:ℚ)+6 ≠ 0 ∧ (30:ℚ)+30 ≠ 0 := by norm_num

theorem raw_sum (hi : constantCoeff I = 1) :
    First8 (cross₂ b₁ (gp G) I + cross₂ b₂ (gt G) I) (raw₁ + raw₂) :=
  first_sum (raw_first₁ hi) (raw_first₂ hi) values.1 values.2.1 sums_ne.1

theorem paid_sum (hi : constantCoeff I = 1) :
    First8 (cross₂ d₁ (gp G) I + cross₂ d₂ (gt G) I) (paid₁ + paid₂) :=
  first_sum (paid_first₁ hi) (paid_first₂ hi) values.2.2.1 values.2.2.2 sums_ne.2

theorem mul_var_nonneg {a : G21.T} (h : Nonneg3 a) (i : Fin 3) :
    Nonneg3 (a * MvPolynomial.X i) :=
  fun m ↦ (MvPolynomial.coeff_mul_X' m i a).symm ▸
    iteInduction (motive := fun v : ℚ ↦ 0 ≤ v) (fun _ ↦ h _) (fun _ ↦ le_rfl)

theorem outer_nonneg {a : G21.T} (h : Nonneg3 a) (i : Fin 3) :
    Nonneg3 (p₃ * a * MvPolynomial.X i) :=
  mul_var_nonneg ((mul_comm a p₃) ▸ mul_var_nonneg h 0) i

theorem paid_nonneg : Nonneg3 paid₁ ∧ Nonneg3 paid₂ := by
  simpa [paid₁, paid₂, d₁, d₂, var3, map_ofNat] using
    And.intro (outer_nonneg corrected_nonneg.1 1) (outer_nonneg corrected_nonneg.2 0)

end
end SimpleTwoSided.G21K
