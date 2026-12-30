import G21Return
import Mathlib.RingTheory.PowerSeries.Order

namespace SimpleTwoSided.G21N
open G21F PowerSeries
noncomputable section

/-- A lower bound and the coefficient at that bound. Nonvanishing is separate. -/
structure Initial (f : Tri) (n : ℕ) (a : G21.T) : Prop where
  low : ∀ k < n, coeff k f = 0
  value : coeff n f = a

namespace Initial
variable {f g : Tri} {m n : ℕ} {a b : G21.T}

theorem split (h : Initial f m a) :
    ∃ u : Tri, f = X^m * u ∧ constantCoeff u = a :=
  let ⟨u, hu⟩ := X_pow_dvd_iff.mpr h.low
  ⟨u, hu, by simpa [hu, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply] using h.value⟩

theorem of_split (u : Tri) (hf : f = X^m * u) (hu : constantCoeff u = a) :
    Initial f m a :=
  ⟨X_pow_dvd_iff.mp ⟨u, hf⟩, by simp [hf, coeff_X_pow_mul', coeff_zero_eq_constantCoeff_apply, hu]⟩

theorem mul (h : Initial f m a) (i : Initial g n b) : Initial (f*g) (m+n) (a*b) :=
  let ⟨u, hu, eu⟩ := h.split
  let ⟨v, hv, ev'⟩ := i.split
  of_split (u*v) (by rw [hu, hv, pow_add, mul_mul_mul_comm])
    ((map_mul constantCoeff u v).trans (congrArg₂ (· * ·) eu ev'))

theorem add (h : Initial f m a) (i : Initial g m b) : Initial (f+g) m (a+b) :=
  ⟨fun k hk ↦ (map_add (coeff k) f g).trans
    ((congrArg₂ (· + ·) (h.low k hk) (i.low k hk)).trans (zero_add _)),
   (map_add (coeff m) f g).trans (congrArg₂ (· + ·) h.value i.value)⟩

theorem sq (h : Initial f m a) : Initial (f^2) (m+m) (a^2) := by
  simpa only [pow_two] using h.mul h

theorem at_zero (h : constantCoeff f = a) : Initial f 0 a :=
  ⟨fun k hk ↦ (Nat.not_lt_zero k hk).elim, (coeff_zero_eq_constantCoeff_apply _).trans h⟩

theorem exact_order (h : Initial f m a) (ha : a ≠ 0) : order f = m :=
  order_eq_nat.mpr ⟨h.value.trans_ne ha, h.low⟩

theorem shift (n : ℕ) : Initial (X^n) n 1 :=
  of_split 1 (mul_one _).symm (map_one _)

theorem var (i : Fin 3) : Initial (var3 i) 0 (MvPolynomial.X i) :=
  at_zero (constantCoeff_C _)

end Initial

local notation "p₀" => var3 0
local notation "y₀" => var3 1
local notation "z₀" => var3 2
local notation "p₁" => (MvPolynomial.X 0 : G21.T)
local notation "y₁" => (MvPolynomial.X 1 : G21.T)
local notation "z₁" => (MvPolynomial.X 2 : G21.T)

def baseTerm (v : Tri) : Tri := p₀*X^4*(v+4*p₀*X+p₀*z₀*X^2)

theorem prefactor (n : ℕ) : Initial (p₀*X^n) n p₁ :=
  by simpa only [Nat.zero_add, mul_one] using (Initial.var 0).mul (Initial.shift n)

theorem base_initial (i : Fin 3) :
    Initial (baseTerm (var3 i)) 4 (p₁ * MvPolynomial.X i) :=
  (prefactor 4).mul (Initial.at_zero (by simp [var3]))

theorem trunc_four : G21F.trunc 4 G = 0 :=
  PowerSeries.ext fun k ↦ (coeff_mk k _).trans
    ((ite_eq_right_iff.mpr (fits_G.low k)).trans (map_zero (coeff k)).symm)

theorem part_zero (i : Fin 3) : part i 0 = 0 :=
  PowerSeries.ext fun k ↦ by simp

theorem numerator_zero : nn 0 = baseTerm y₀ := by
  simp [nn, qq, gp, gt, part_zero, baseTerm]

theorem quot_zero_four : coeff 4 (quot3 0) = p₁*y₁ :=
  let hi : Initial (invOfUnit (dd 0) 1) 0 1 := Initial.at_zero (by simp)
  let hn : Initial (nn 0) 4 (p₁*y₁) := numerator_zero.symm ▸ base_initial 1
  (hn.mul hi).value.trans (mul_one _)

open Formal in
theorem linear_three : G21.subst3 0 = linear 3 (small 3) := by
  simp [small, linear, moment, du, dv]

/-- Read degree four from the truncated recurrence at k=3. No positivity
or assumed value of the fourth row is needed. -/
theorem G_four : coeff 4 G = p₁*y₁ := by
  rw [show 4 = 3+1 from rfl, row_identity 3
    (MvPolynomial.isWeightedHomogeneous_zero _ _ _) linear_three,
    zero_add, trunc_four, quot_zero_four]

theorem G_initial : Initial G 4 (p₁*y₁) := ⟨fits_G.low, G_four⟩

theorem Initial.part_at {n : ℕ} {f : Tri} {a : G21.T} (h : Initial f n a) (i : Fin 3) :
    Initial (part i f) n (MvPolynomial.pderiv i a) :=
  ⟨fun k hk ↦ (coeff_part k i f).trans
    ((congrArg (MvPolynomial.pderiv i) (h.low k hk)).trans (map_zero _)),
   (coeff_part n i f).trans (congrArg (MvPolynomial.pderiv i) h.value)⟩

theorem Initial.dx_at {n : ℕ} {f : Tri} {a : G21.T} (h : Initial f (n+1) a) :
    Initial (derivative G21.T f) n (a * (n+1)) :=
  ⟨fun k hk ↦ (coeff_derivative f k).trans
    (mul_eq_zero_of_left (h.low (k+1) (Nat.succ_lt_succ hk)) _),
   (coeff_derivative f n).trans (congrArg (· * (n+1 : G21.T)) h.value)⟩

theorem P_initial : Initial (gp G) 4 y₁ := by
  simpa [gp, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X] using G_initial.part_at 0

theorem T_initial : Initial (gt G) 4 p₁ := by
  simpa [gt, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X] using
    (G_initial.part_at 1).add (G_initial.part_at 2)

theorem dx_initial : Initial (derivative G21.T G) 3 (4*(p₁*y₁)) := by
  simpa only [Nat.cast_ofNat, show (3:G21.T) + 1 = 4 by norm_num, mul_comm] using
    Initial.dx_at (n := 3) G_initial

end
end SimpleTwoSided.G21N
