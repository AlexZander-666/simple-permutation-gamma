import Recovery
import G21Geom
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-! Signed rows in three independent variables. The two chain rules and
the Euler identity here use no assumption on the signs of the rows. -/
namespace SimpleTwoSided.G21F
open G21 Formal Formal.G21L3 PowerSeries
noncomputable section

abbrev Tri := PowerSeries G21.T
def G : Tri := mk fun n ↦ if 4 ≤ n then signedLift n else 0
def part (i : Fin 3) (F : Tri) : Tri :=
  mk fun n ↦ MvPolynomial.pderiv i (coeff n F)
def gp (F : Tri) := part 0 F
def gt (F : Tri) := part 1 F + part 2 F
def ev : Tri →+* PS := PowerSeries.map subst3
def var3 (i : Fin 3) : Tri := C (MvPolynomial.X i)
def trunc (n : ℕ) (F : Tri) : Tri := mk fun k ↦ if k < n then coeff k F else 0

theorem row (n : ℕ) : coeff n G = if 4 ≤ n then signedLift n else 0 := coeff_mk _ _
theorem gamma_row {n i j : ℕ} (hn : 4 ≤ n) (hij : 2*i+j ≤ n-1) :
    MvPolynomial.coeff (triple (n-1) i j) (coeff n G) = (gammaZ n i j : ℚ) := by
  rw [row, if_pos hn]
  exact recover_coeff (signedLift_spec n).1 (signedLift_spec n).2 i j hij

@[simp] theorem coeff_part (n : ℕ) (i : Fin 3) (F : Tri) :
    coeff n (part i F) = MvPolynomial.pderiv i (coeff n F) := coeff_mk _ _
@[simp] theorem coeff_ev (n : ℕ) (F : Tri) : coeff n (ev F) = subst3 (coeff n F) :=
  coeff_map _ _ _

theorem ev_G : ev G = S := by
  apply PowerSeries.ext
  intro n
  rw [coeff_ev, row, coeff_S, small, apply_ite subst3, (signedLift_spec n).2, map_zero]

theorem ev_dx (F : Tri) : ev (derivative G21.T F) = dx (ev F) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_ev, dx, coeff_derivative, map_mul, map_add, map_natCast, map_one]

theorem ev_Gx : ev (derivative G21.T G) = dx S := by rw [ev_dx, ev_G]

theorem ev_trunc (n : ℕ) (F : Tri) : ev (trunc n F) = cut n (ev F) := by
  apply PowerSeries.ext
  intro k
  simp only [coeff_ev, trunc, cut, coeff_mk, apply_ite subst3, map_zero]

theorem part_trunc (i : Fin 3) (n : ℕ) (F : Tri) :
    part i (trunc n F) = trunc n (part i F) := by
  apply PowerSeries.ext
  intro k
  by_cases h : k < n <;> simp [trunc, h]

theorem gt_trunc (n : ℕ) (F : Tri) : gt (trunc n F) = trunc n (gt F) := by
  apply PowerSeries.ext
  intro k
  by_cases h : k < n <;> simp [trunc, gt, h]

open MvPolynomial in
theorem poly_chain (i : Fin 2) (b : Q) (hp : pderiv i p = b)
    (hy : pderiv i y = 1) (hz : pderiv i z = b) (f : G21.T) :
    pderiv i (subst3 f) =
      b * subst3 (pderiv 0 f) + subst3 (pderiv 1 f) + b * subst3 (pderiv 2 f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [subst3]
  | add f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  | mul_X f j hf =>
    have hx : pderiv i (subst3 (MvPolynomial.X j)) =
        b * subst3 (pderiv 0 (MvPolynomial.X j)) + subst3 (pderiv 1 (MvPolynomial.X j)) +
        b * subst3 (pderiv 2 (MvPolynomial.X j)) := by
      fin_cases j <;> simp [subst3, hp, hy, hz, pderiv_X]
    simp only [map_mul, pderiv_mul, map_add, hf, hx]
    ring

theorem series_chain (i : Fin 2) (b : Q) (hp : MvPolynomial.pderiv i p = b)
    (hy : MvPolynomial.pderiv i y = 1) (hz : MvPolynomial.pderiv i z = b) (F : Tri) :
    d i (ev F) = C b * ev (gp F) + ev (part 1 F) + C b * ev (part 2 F) := by
  apply PowerSeries.ext
  intro n
  simp only [coeff_d, map_add, coeff_C_mul, coeff_ev, gp, coeff_part]
  exact poly_chain i b hp hy hz _

theorem chain_s :
    d 0 S = C v * ev (gp G) + ev (part 1 G) + C v * ev (part 2 G) := by
  rw [← ev_G]
  apply series_chain <;>
    simp [z, p, y, u, v, MvPolynomial.pderiv_X]

theorem chain_t :
    d 1 S = C u * ev (gp G) + ev (part 1 G) + C u * ev (part 2 G) := by
  rw [← ev_G]
  apply series_chain <;>
    simp [z, p, y, u, v, MvPolynomial.pderiv_X]

theorem euler_row (n : ℕ) :
    ((n : G21.T) - 1) * coeff n G =
      2 * (MvPolynomial.X 0 * MvPolynomial.pderiv 0 (coeff n G)) +
      (MvPolynomial.X 1 * MvPolynomial.pderiv 1 (coeff n G) +
       MvPolynomial.X 2 * MvPolynomial.pderiv 2 (coeff n G)) := by
  rw [row]
  split
  next hn =>
    have h := (signedLift_spec n).1.sum_weight_X_mul_pderiv
    simpa [Fin.sum_univ_succ, wt, nsmul_eq_mul, Nat.cast_sub (show 1 ≤ n by omega)]
      using h.symm
  next => simp

theorem euler :
    X * derivative G21.T G - G =
      2 * (var3 0 * gp G) + (var3 1 * part 1 G + var3 2 * part 2 G) := by
  apply PowerSeries.ext
  intro n
  have h : coeff n (X * derivative G21.T G) = (n : G21.T) * coeff n G := by
    cases n with
    | zero => simp
    | succ k => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]
  rw [map_sub, h, ← sub_one_mul, euler_row]
  simp only [two_mul, map_add, var3, coeff_C_mul, gp, coeff_part]

theorem euler_ev :
    X * dx S - S =
      2 * (C p * ev (gp G)) + (C y * ev (part 1 G) + C z * ev (part 2 G)) := by
  have h := congrArg ev euler
  simp only [map_sub, map_mul, map_add, map_ofNat, ev_Gx, ev_G] at h
  simpa [ev, var3, subst3] using h

theorem signed_jets :
    L 0 u S = jet u v (ev (gp G)) (ev (gt G)) ∧
    L 1 v S = jet v u (ev (gp G)) (ev (gt G)) := by
  constructor <;>
    simp only [L, M, ← add_sub_assoc, add_sub_right_comm, chain_s, chain_t, jet, gt,
      map_add, map_mul, map_one] <;>
    rw [euler_ev] <;> simp only [z, y, p, map_add, map_mul, map_one] <;> ring

end
end SimpleTwoSided.G21F
