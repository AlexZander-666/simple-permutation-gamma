import G21NBase

/-! The four columns immediately following the master identity. All
coefficients here live in the independent ring before substitution. -/
namespace SimpleTwoSided.G21N
open G21F PowerSeries
noncomputable section

local notation "p₀" => var3 0
local notation "y₀" => var3 1
local notation "z₀" => var3 2
local notation "p₁" => (MvPolynomial.X 0 : G21.T)
local notation "y₁" => (MvPolynomial.X 1 : G21.T)
local notation "z₁" => (MvPolynomial.X 2 : G21.T)

def rationalPart : Tri := baseTerm y₀
def derivativePart : Tri := baseTerm z₀ * derivative G21.T G
def crossPart : Tri := p₀*X^2*(kk₁*gp G + kk₂*gt G)
def quadraticPart : Tri := p₀*aa^2*qq G

theorem decomposition :
    nn G = rationalPart + derivativePart + crossPart + quadraticPart := rfl

theorem rational_initial : Initial rationalPart 4 (p₁*y₁) := base_initial 1

theorem derivative_initial : Initial derivativePart 7 (p₁*z₁ * (4*(p₁*y₁))) :=
  (base_initial 2).mul dx_initial

theorem k1_initial : Initial kk₁ 0 (y₁*z₁ + 4*p₁) :=
  Initial.at_zero (by simp [kk₁, var3, map_ofNat])

theorem k2_initial : Initial kk₂ 0 (2*(z₁+y₁)) :=
  Initial.at_zero (by simp [kk₂, var3, map_ofNat])

theorem cross_initial :
    Initial crossPart 6 (p₁*((y₁*z₁+4*p₁)*y₁ + 2*(z₁+y₁)*p₁)) :=
  (prefactor 2).mul ((k1_initial.mul P_initial).add (k2_initial.mul T_initial))

theorem yz_initial : Initial (z₀+y₀) 0 (z₁+y₁) :=
  (Initial.var 2).add (Initial.var 1)

theorem mixed_initial : Initial (y₀*z₀+4*p₀) 0 (y₁*z₁+4*p₁) :=
  Initial.at_zero (by simp [var3, map_ofNat])

theorem Q_initial :
    Initial (qq G) 8
      (p₁*(z₁+y₁)*y₁^2 + (y₁*z₁+4*p₁)*y₁*p₁ + (z₁+y₁)*p₁^2) :=
  ((((Initial.var 0).mul yz_initial).mul P_initial.sq).add
    ((mixed_initial.mul P_initial).mul T_initial)).add (yz_initial.mul T_initial.sq)

theorem quadratic_initial :
    Initial quadraticPart 8
      (p₁*(p₁*(z₁+y₁)*y₁^2 + (y₁*z₁+4*p₁)*y₁*p₁ + (z₁+y₁)*p₁^2)) :=
  let h : Initial (p₀*aa^2) 0 p₁ := Initial.at_zero (by simp [aa, var3])
  h.mul Q_initial

/-- A single nonzero value certifies nonvanishing in the independent ring.
This is not the map substituting st, s+t and 1+st. -/
def atOnes : G21.T →+* ℚ := MvPolynomial.eval (fun _ ↦ 1)

theorem initial_values :
    atOnes (coeff 4 rationalPart) = 1 ∧
    atOnes (coeff 7 derivativePart) = 4 ∧
    atOnes (coeff 6 crossPart) = 9 ∧
    atOnes (coeff 8 quadraticPart) = 9 := by
  norm_num [rational_initial.value, derivative_initial.value, cross_initial.value,
    quadratic_initial.value, atOnes]

theorem nonzero_of_value {a : G21.T} {q : ℚ} (h : atOnes a = q) (hq : q ≠ 0) :
    a ≠ 0 :=
  fun hz ↦ hq (h.symm.trans ((congrArg atOnes hz).trans (map_zero _)))

theorem nonzero :
    coeff 4 rationalPart ≠ 0 ∧ coeff 7 derivativePart ≠ 0 ∧
    coeff 6 crossPart ≠ 0 ∧ coeff 8 quadraticPart ≠ 0 :=
  ⟨nonzero_of_value initial_values.1 one_ne_zero,
   nonzero_of_value initial_values.2.1 (by decide),
   nonzero_of_value initial_values.2.2.1 (by decide),
   nonzero_of_value initial_values.2.2.2 (by decide)⟩

theorem vanishing :
    (∀ k < 4, coeff k rationalPart = 0) ∧
    (∀ k < 7, coeff k derivativePart = 0) ∧
    (∀ k < 6, coeff k crossPart = 0) ∧
    (∀ k < 8, coeff k quadraticPart = 0) :=
  ⟨rational_initial.low, derivative_initial.low, cross_initial.low, quadratic_initial.low⟩

theorem exact_orders :
    order rationalPart = 4 ∧ order derivativePart = 7 ∧
    order crossPart = 6 ∧ order quadraticPart = 8 :=
  ⟨order_eq_nat.mpr ⟨nonzero.1, vanishing.1⟩,
   order_eq_nat.mpr ⟨nonzero.2.1, vanishing.2.1⟩,
   order_eq_nat.mpr ⟨nonzero.2.2.1, vanishing.2.2.1⟩,
   order_eq_nat.mpr ⟨nonzero.2.2.2, vanishing.2.2.2⟩⟩

theorem Initial.add_higher {f g : Tri} {m n : ℕ} {a b : G21.T}
    (h : Initial f m a) (i : Initial g n b) (lt : m < n) : Initial (f+g) m a :=
  let hz : Initial g m 0 := ⟨fun k hk ↦ i.low k (hk.trans lt), i.low m lt⟩
  (congrArg (Initial (f+g) m) (add_zero a)).mp (h.add hz)

theorem numerator_initial : Initial (nn G) 4 (p₁*y₁) :=
  ((rational_initial.add_higher derivative_initial (by decide)).add_higher
    cross_initial (by decide)).add_higher quadratic_initial (by decide)

theorem numerator_order : order (nn G) = 4 :=
  numerator_initial.exact_order (rational_initial.value.symm.trans_ne nonzero.1)

theorem table :
    nn G = rationalPart + derivativePart + crossPart + quadraticPart ∧
    order rationalPart = 4 ∧ order derivativePart = 7 ∧
    order crossPart = 6 ∧ order quadraticPart = 8 :=
  ⟨decomposition, exact_orders⟩

end
end SimpleTwoSided.G21N
