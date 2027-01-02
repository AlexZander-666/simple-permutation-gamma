import PositiveRhs

/-! Coefficientwise form of eq:geom after evaluation.  The input is the
actual numerator in Formal.reduced, with L applied to the input series.
No import of Theorem or use of the positivity conclusion. -/
namespace SimpleTwoSided.Formal.G21L3
noncomputable section
open PowerSeries

def invC : PS := invOfUnit den 1
def num (f : PS) : PS :=
  C p*X^4*base0 + C p*X^4*base1*dx f +
  C p*X^2*mix (L 0 u f) (L 1 v f) + C p*A^2*(L 0 u f*L 1 v f)
def first (f : PS) : PS := num f * invC
def ratio (f : PS) : PS := A^2*dx f * invC
def summand (f : PS) (q : ℕ) : PS := first f * ratio f ^ q

theorem den_invC : den * invC = 1 :=
  mul_invOfUnit den 1 (by simp [den_loss, loss_start.coeff0])

/-- Clear exactly the denominator used by the archived elimination. -/
theorem balance : den * Z = A^2*dx S * Z + num S :=
  (reduced Blocks.main).trans (by simp only [num, add_assoc])

variable {i j n : ℕ} {a b c : PS}

theorem starts_mul (ha : Starts i a) (hb : Starts j b) : Starts (i+j) (a*b) :=
  let h : Agree i a 0 := fun k hk => (ha k hk).trans (map_zero _).symm
  fun k hk => ((h.delay hb) k hk).trans (by simp)

theorem starts_pow (ha : Starts i a) (q : ℕ) : Starts (i*q) (a^q) :=
  Nat.rec (motive := fun t => Starts (i*t) (a^t))
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
    (fun t ih => by simpa only [Nat.mul_succ, pow_succ] using starts_mul ih ha) q

/-- Extract a coefficient from a balance valid only through that degree.
The discarded remainder is exactly a * b^m, even for m = 0. -/
theorem finite_coeff {m : ℕ} (h : Agree (n+1) (a*(1-b)) c)
    (ht : Starts (n+1) (a*b^m)) :
    coeff n a = ∑ q ∈ Finset.range m, coeff n (c*b^q) :=
  let e := (h.right (∑ q ∈ Finset.range m, b^q)) n (Nat.lt_succ_self n)
  by
    rw [mul_assoc, mul_neg_geom_sum, mul_sub, mul_one, map_sub,
        ht n (Nat.lt_succ_self n), sub_zero, Finset.mul_sum, map_sum] at e
    exact e

theorem agree_of_eq (h : a = b) (m : ℕ) : Agree m a b :=
  fun k _ => congrArg (coeff k) h

theorem invC_coeff (k : ℕ) :
    coeff k invC = ∑ q ∈ Finset.range (k+1), coeff k (loss^q) :=
  let e : invC * (1-loss) = 1 := (congrArg (invC * ·) den_loss.symm).trans
    ((mul_comm _ _).trans den_invC)
  let ht : Starts (k+1) (invC*loss^(k+1)) :=
    by simpa only [one_mul] using (starts_pow loss_start (k+1)).left invC
  by simpa only [one_mul] using finite_coeff (agree_of_eq e (k+1)) ht

theorem gp_invC : GP 0 invC :=
  fun k => (invC_coeff k).symm ▸
    (show Gr ((k:ℤ)+0) (∑ q ∈ Finset.range (k+1), coeff k (loss^q)) from
      Gr.sum fun q _ => (show GP 0 (loss^q) by simpa using gp_loss.pow q) k)

theorem ratio_start (h : Starts 4 a) : Starts 3 (ratio a) :=
  (h.deriv.left (A^2)).mul invC

theorem starts_add (ha : Starts i a) (hb : Starts i b) : Starts i (a+b) :=
  fun k hk => (map_add (coeff k) a b).trans (by simp only [ha k hk, hb k hk, zero_add])

theorem L_start (ha : Starts 4 a) (t : Fin 2) (r : Q) : Starts 4 (L t r a) :=
  fun k hk => by simp [coeff_L, ha k hk]

theorem mix_start (ha : Starts 4 a) (hb : Starts 4 b) : Starts 4 (mix a b) :=
  starts_add ((starts_add ha hb).left _) ((starts_add (ha.left _) (hb.left _)).left _)

/-- Order bounds for the four sources in eq:master, in manuscript order. -/
theorem source_orders (ha : Starts 4 a) :
    Starts 4 (C p*X^4*base0) ∧ Starts 7 (C p*X^4*base1*dx a) ∧
    Starts 6 (C p*X^2*mix (L 0 u a) (L 1 v a)) ∧
    Starts 8 (C p*A^2*(L 0 u a*L 1 v a)) :=
  let h := (Starts.xpow 4).left (C p)
  let h₀ := L_start ha 0 u
  let h₁ := L_start ha 1 v
  ⟨h.mul base0, starts_mul (h.mul base1) ha.deriv,
    starts_mul ((Starts.xpow 2).left (C p)) (mix_start h₀ h₁), (starts_mul h₀ h₁).left _⟩

theorem num_start (ha : Starts 4 a) : Starts 4 (num a) :=
  let h := source_orders ha
  starts_add (starts_add (starts_add h.1 (h.2.1.mono (by decide)))
    (h.2.2.1.mono (by decide))) (h.2.2.2.mono (by decide))

theorem term_start (ha : Starts 4 a) (q : ℕ) : Starts (4+3*q) (summand a q) :=
  starts_mul ((num_start ha).mul invC) (starts_pow (ratio_start ha) q)

theorem L_agree (h : Agree n a b) (t : Fin 2) (r : Q) :
    Agree n (L t r a) (L t r b) :=
  fun k hk => by rw [coeff_L, coeff_L, h k hk]

theorem mix_agree (h : Agree n a b) :
    Agree (n+2) (C p*X^2*mix (L 0 u a) (L 1 v a)) (C p*X^2*mix (L 0 u b) (L 1 v b)) :=
  let h₀ := L_agree h 0 u
  let h₁ := L_agree h 1 v
  let hm : Agree n (mix (L 0 u a) (L 1 v a)) (mix (L 0 u b) (L 1 v b)) :=
    ((h₀.add h₁).left _).add (((h₀.left _).add (h₁.left _)).left _)
  hm.delayLeft ((Starts.xpow 2).left (C p))

theorem square_agree (h : Agree n a b) (ha : Starts 4 a) (hb : Starts 4 b) :
    Agree (n+4) (C p*A^2*(L 0 u a*L 1 v a)) (C p*A^2*(L 0 u b*L 1 v b)) :=
  (((L_agree h 0 u).delay (L_start ha 1 v)).trans
    ((L_agree h 1 v).delayLeft (L_start hb 0 u))).left _

theorem derivative_agree (h : Agree n a b) :
    Agree (n+3) (C p*X^4*base1*dx a) (C p*X^4*base1*dx b) :=
  (h.deriv.delayLeft (((Starts.xpow 4).left (C p)).mul base1)).mono (by omega)

theorem first_agree (h : Agree n a b) (ha : Starts 4 a) (hb : Starts 4 b) :
    Agree (n+2) (first a) (first b) :=
  ((((Agree.refl _ _).add ((derivative_agree h).mono (by omega))).add
    (mix_agree h)).add ((square_agree h ha hb).mono (by omega))).right invC

theorem ratio_agree (h : Agree n a b) : Agree (n-1) (ratio a) (ratio b) :=
  (h.deriv.left (A^2)).right invC

theorem ratio_pow_agree (h : Agree n a b) (q : ℕ) :
    Agree (n-1) (ratio a ^ q) (ratio b ^ q) :=
  Nat.rec (motive := fun t => Agree (n-1) (ratio a ^ t) (ratio b ^ t))
    (by simpa only [pow_zero] using Agree.refl (n-1) (1 : PS))
    (fun t ih => by simpa only [pow_succ] using ih.mul (ratio_agree h)) q

/-- Changing only the denominator first affects degree n+3 or higher. -/
theorem denominator_cut (n q : ℕ) :
    Agree (n+3) (summand S q) (first S * ratio (cut n S) ^ q) :=
  let hf : Starts 4 (first S) := (num_start starts_S).mul invC
  ((ratio_pow_agree (Agree.cut_eq n S) q).delayLeft hf).mono (by omega)

theorem term_cut (n q : ℕ) :
    Agree (n+2) (summand S q) (summand (cut n S) q) :=
  ((denominator_cut n q).mono (by omega)).trans
    ((first_agree (Agree.cut_eq n S) starts_S (starts_S.cut_eq n)).right _)

/-- Exactly the indices q for which 4 + 3q ≤ n. -/
def count (n : ℕ) := (n-1)/3

theorem mem_count (n q : ℕ) : q ∈ Finset.range (count n) ↔ 4+3*q ≤ n :=
  (Finset.mem_range).trans (by unfold count; omega)

/- Explicit evaluated quotient and coefficientwise infinite sum. -/
def divisor (f : PS) : PS := den - A^2*dx f
def quotient (f : PS) : PS := num f * invOfUnit (divisor f) 1

theorem divisor_unit (h : Starts 4 a) : divisor a * invOfUnit (divisor a) 1 = 1 :=
  let hd : Starts 1 (dx a) := h.deriv.mono (by decide)
  mul_invOfUnit _ _ (by simp [divisor, den_loss, loss_start.coeff0, hd.coeff0])

theorem Z_quotient : Z = quotient S :=
  let e : Z * divisor S = num S := by
    unfold divisor
    linear_combination balance
  calc
    Z = Z * (divisor S * invOfUnit (divisor S) 1) := by rw [divisor_unit starts_S, mul_one]
    _ = quotient S := by rw [← mul_assoc, e, quotient]

theorem quotient_balance (ha : Starts 4 a) :
    quotient a * (1-ratio a) = first a :=
  let h : 1-ratio a = divisor a * invC := by
    rw [divisor, sub_mul, den_invC, ratio]
  calc
    _ = num a * (divisor a * invOfUnit (divisor a) 1) * invC := by
      rw [quotient, h]
      ac_rfl
    _ = first a := by rw [divisor_unit ha, mul_one, first]

/-- Equation eq:geom, including the left-hand side, for S and every cut of S. -/
theorem quotient_geom (ha : Starts 4 a) (k : ℕ) :
    coeff k (quotient a) = ∑ q ∈ Finset.range (count k), coeff k (summand a q) :=
  let hq : Starts 4 (quotient a) := (num_start ha).mul _
  finite_coeff (agree_of_eq (quotient_balance ha) (k+1))
    ((starts_mul hq (starts_pow (ratio_start ha) (count k))).mono (by unfold count; omega))

theorem quotient_cut (n : ℕ) : Agree (n+2) (quotient S) (quotient (cut n S)) :=
  fun k hk => (quotient_geom starts_S k).trans
    ((Finset.sum_congr rfl fun q _ => term_cut n q k hk).trans
      (quotient_geom (starts_S.cut_eq n) k).symm)

theorem coeff_Z (n : ℕ) :
    coeff n Z = ∑ q ∈ Finset.range (count n), coeff n (summand S q) :=
  (congrArg (coeff n) Z_quotient).trans (quotient_geom starts_S n)

theorem coeff_Z_cut (n : ℕ) :
    coeff n Z = ∑ q ∈ Finset.range (count n), coeff n (summand (cut n S) q) :=
  (coeff_Z n).trans (Finset.sum_congr rfl fun q _ => term_cut n q n (by omega))

/- Match the actual L-components of the truncated series in *all* degrees.
No choice of components at or above n is used. -/
def jet (s t : Q) (f g : PS) : PS := C (t*(1+s))*f + C (1+t)*g

theorem jet_cut (s t : Q) (f g : PS) (n : ℕ) :
    cut n (jet s t f g) = jet s t (cut n f) (cut n g) :=
  PowerSeries.ext fun k => by
    by_cases hk : k < n <;>
      simp only [cut, coeff_mk, jet, map_add (coeff k), coeff_C_mul, hk, ↓reduceIte, mul_zero, add_zero]

theorem cut_L (f : PS) (n : ℕ) (t : Fin 2) (r : Q) :
    cut n (L t r f) = L t r (cut n f) :=
  PowerSeries.ext fun k => by
    by_cases hk : k < n <;> simp [cut, coeff_L, hk]

theorem cut_agree (h : Agree n a b) : cut n a = cut n b :=
  PowerSeries.ext fun k => by simp only [cut, coeff_mk, ite_congr rfl (fun hk => h k hk) (fun _ => rfl)]

/-- The induction hypothesis is strictly below n. -/
def Earlier (n : ℕ) := ∀ m < n, Pos (m-1) (small m)

theorem jet_match (hs : Earlier n) :
    L 0 u (cut n S) = jet u v (cut n jp) (cut n jt) ∧
    L 1 v (cut n S) = jet v u (cut n jp) (cut n jt) :=
  let h := component_match hs
  ⟨(cut_L S n 0 u).symm.trans ((cut_agree h.1).trans
    (by simpa only [jet, lu, map_mul, map_add, map_one] using jet_cut u v jp jt n)),
   (cut_L S n 1 v).symm.trans ((cut_agree h.2).trans
    (by simpa only [jet, lv, map_mul, map_add, map_one] using jet_cut v u jp jt n))⟩

/-- Evaluations of eq:K. K₁ and K₂ individually have signed coefficients. -/
def K₁ : PS := C y*C z+4*C p+4*C p*(C y+C z)*X+C p*(2*C z^2+C y*C z-4*C p)*X^2
def K₂ : PS := 2*(C z+C y)+2*(4*C p+C y*C z)*X+(2*C p*C z+C y*C z^2-2*C p*C y)*X^2
def quad (f g : PS) : PS :=
  C p*(C z+C y)*f^2+k1*f*g+(C z+C y)*g^2

theorem mix_jet (f g : PS) :
    mix (jet u v f g) (jet v u f g) = K₁*f + K₂*g := by
  simpa only [jet, K₁, K₂, mix, z, y, p, map_add, map_one, map_mul] using
    Kernel.mixed (C u) (C v) X f g

theorem quad_jet (f g : PS) :
    jet u v f g * jet v u f g = quad f g := by
  simpa only [jet, quad, k1, z, y, p, map_add, map_one, map_mul] using
    Kernel.square (C u) (C v) f g

theorem absorb₁ : K₁ - k1*den = rem1 := Kernel.absorb_one (C p) (C y) (C z) X
theorem absorb₂ : K₂ - k2*den = rem2 := Kernel.absorb_two (C p) (C y) (C z) X

theorem gp_K₁_div : GP 2 (K₁ * invC) :=
  let e : K₁ * invC = k1 + rem1 * invC := by
    linear_combination invC * absorb₁ + k1 * den_invC
  e.symm ▸ gp_k1.add (gp_rem1.mul gp_invC)

theorem gp_K₂_div : GP 1 (K₂ * invC) :=
  let e : K₂ * invC = k2 + rem2 * invC := by
    linear_combination invC * absorb₂ + k2 * den_invC
  e.symm ▸ gp_k2.add (gp_rem2.mul gp_invC)

theorem gp_quad (ha : GP (-3) a) (hb : GP (-2) b) : GP (-3) (quad a b) :=
  (((GP.cp.mul (GP.cz.add GP.cy)).mul (ha.pow 2)).add ((gp_k1.mul ha).mul hb)).add
    ((GP.cz.add GP.cy).mul (hb.pow 2))

theorem gp_cut_S (hs : Earlier n) : GP (-1) (cut n S) :=
  GP_cut fun k hk =>
    ⟨by simpa only [coeff_S, show ((k:ℤ)+(-1)).toNat = k-1 by omega] using hs k hk,
     fun h => starts_S k (by omega)⟩

theorem gp_ratio_cut (hs : Earlier n) : GP 0 (ratio (cut n S)) :=
  ((gp_A.pow 2).mul (gp_cut_S hs).deriv).mul gp_invC

theorem gp_mix_div (ha : GP (-3) a) (hb : GP (-2) b) :
    GP (-1) (C p*X^2*(K₁*a+K₂*b)*invC) :=
  let e : C p*X^2*(K₁*a+K₂*b)*invC =
      C p*X^2*((K₁*invC)*a+(K₂*invC)*b) := by ring
  e.symm ▸ (GP.cp.mul (GP.x.pow 2)).mul ((gp_K₁_div.mul ha).add (gp_K₂_div.mul hb))

theorem gp_first_cut (hs : Earlier n) : GP (-1) (first (cut n S)) :=
  let h := jet_match hs
  let hp : GP (-3) (cut n jp) := GP_cut fun k _ => gp_jp k
  let ht : GP (-2) (cut n jt) := GP_cut fun k _ => gp_jt k
  let hx := GP.cp.mul (GP.x.pow 4)
  let hbase := (hx.mul gp_base0).add ((hx.mul gp_base1).mul (gp_cut_S hs).deriv)
  let hsq := (GP.cp.mul (gp_A.pow 2)).mul (gp_quad hp ht)
  by
    rw [first, num, h.1, h.2, mix_jet, quad_jet, add_mul, add_mul]
    exact ((hbase.mul gp_invC).add (gp_mix_div hp ht)).add (hsq.mul gp_invC)

theorem gp_term_cut (hs : Earlier n) (q : ℕ) : GP (-1) (summand (cut n S) q) :=
  (gp_first_cut hs).mul (show GP 0 (ratio (cut n S)^q) by simpa using (gp_ratio_cut hs).pow q)

theorem weight_Z (hs : Earlier n) : Gr ((n:ℤ)+(-1)) (coeff n Z) :=
  (coeff_Z_cut n).symm ▸
    (show Gr ((n:ℤ)+(-1)) (∑ q ∈ Finset.range (count n), coeff n (summand (cut n S) q))
      from Gr.sum fun q _ => gp_term_cut hs q n)

/-- Coefficientwise interface to the archived U,Z,S induction. -/
theorem rhs_cut_eq_sum (hs : Earlier n) :
    coeff n (rhs (cut n U) (cut n S) (cut n Z) + Y) =
      ∑ q ∈ Finset.range (count n), coeff n (summand (cut n S) q) :=
  let h := ((approx_rhs hs).trans (rhs_cut n)).add (Agree.refl (n+1) Y)
  (h n (Nat.lt_succ_self n)).symm.trans
    ((congrArg (coeff n) (sub_add_cancel Z Y)).trans (coeff_Z_cut n))

theorem coeff_S_cut (k : ℕ) :
    small (k+1) = linear k (small k) +
      ∑ q ∈ Finset.range (count (k+1)), coeff (k+1) (summand (cut (k+1) S) q) := by
  rw [← coeff_Z_cut, Z, map_sub, coeff_B, coeff_S, coeff_S, add_sub_cancel]

theorem weight_step (k : ℕ) (hs : Earlier (k+1)) : Pos k (small (k+1)) :=
  let h : Pos k (coeff (k+1) Z) :=
    by simpa only [show (((k+1:ℕ):ℤ)+(-1)).toNat = k by omega] using (weight_Z hs).1
  let he : small (k+1) = linear k (small k) + coeff (k+1) Z :=
    by rw [Z, map_sub, coeff_B, coeff_S, coeff_S, add_sub_cancel]
  he.symm ▸ (Bridge.linear_small k (hs k (Nat.lt_succ_self k))).add h

/-- Close the manuscript induction directly by the finite sum. -/
theorem small_pos (n : ℕ) : Pos (n-1) (small n) :=
  Nat.strong_induction_on n fun m ih =>
    match m with
    | 0 => by simp [small, Pos.zero]
    | k+1 => weight_step k ih

theorem claim_via_geom : Claim :=
  fun n hn => if h : 4 ≤ n then
    Bridge.integral n hn (by simpa only [small, if_pos h] using small_pos n)
  else Bridge.small_cases n hn (Nat.lt_of_not_ge h)

theorem gp_quotient_cut (hs : Earlier n) : GP (-1) (quotient (cut n S)) :=
  fun k => (quotient_geom (starts_S.cut_eq n) k).symm ▸
    (show Gr ((k:ℤ)+(-1)) (∑ q ∈ Finset.range (count k), coeff k (summand (cut n S) q))
      from Gr.sum fun q _ => gp_term_cut hs q k)

theorem gp_summand (q : ℕ) : GP (-1) (summand S q) :=
  fun k => (term_cut k q k (by omega)).symm ▸
    gp_term_cut (n := k) (fun m _ => small_pos m) q k

theorem gp_quotient : GP (-1) (quotient S) :=
  fun k => (quotient_cut k k (by omega)).symm ▸
    gp_quotient_cut (n := k) (fun m _ => small_pos m) k

theorem master : S = B S + quotient S := by
  rw [← Z_quotient, Z, add_sub_cancel]

theorem linear_cut (n : ℕ) : Agree (n+1) (B S) (B (cut n S)) :=
  fun k hk =>
    match k with
    | 0 => by simp [coeff_zero_eq_constantCoeff_apply]
    | j+1 => by rw [coeff_B, coeff_B, Agree.cut_eq n S j (by omega)]

theorem master_cut (n : ℕ) : Agree (n+1) S (B (cut n S) + quotient (cut n S)) :=
  (agree_of_eq master (n+1)).trans ((linear_cut n).add ((quotient_cut n).mono (by omega)))

/-- A nonnegative rational triangle for each coefficient in the geometric sum.
No claim of integrality for one summand. -/
theorem term_expansion (n q : ℕ) :
    ∃ f : ℕ → ℕ → ℚ, (∀ i j, 0 ≤ f i j) ∧
      coeff n (summand S q) = Bridge.ratExpansion (n-1) f :=
  Bridge.cone (by simpa only [show ((n:ℤ)+(-1)).toNat = n-1 by omega] using
    (gp_summand q n).1)

/-- Weight table: a signed homogeneous representative is a difference
of two evaluated nonnegative representatives of the same shifted weight. -/
def Signed (w : ℤ) (f : PS) : Prop :=
  ∃ g h : PS, GP w g ∧ GP w h ∧ f = g - h

theorem signed_den : Signed 0 den := ⟨1, loss, GP.one, gp_loss, den_loss⟩

theorem signed_of_div {w : ℤ} (h : GP w (a * invC)) : Signed w a :=
  let e : a = a * invC - a * invC * loss :=
    calc
      a = a * (den * invC) := by rw [den_invC, mul_one]
      _ = _ := by rw [den_loss]; ring
  ⟨a * invC, a * invC * loss, h, by simpa only [add_zero] using h.mul gp_loss, e⟩

theorem signed_K₁ : Signed 2 K₁ := signed_of_div gp_K₁_div
theorem signed_K₂ : Signed 1 K₂ := signed_of_div gp_K₂_div
theorem signed_num_cut (hs : Earlier n) : Signed (-1) (num (cut n S)) :=
  signed_of_div (gp_first_cut hs)

theorem signed_num : Signed (-1) (num S) :=
  signed_of_div (show GP (-1) (first S) by simpa only [summand, pow_zero, mul_one] using gp_summand 0)

/- Verify the low-degree support of the chosen jp,jt themselves.  The
component identities determine the two coefficients over the domain Q. -/
theorem det_ne : v*(1+u)*(1+u) - u*(1+v)*(1+v) ≠ 0 :=
  let e : Q →+* ℚ := MvPolynomial.eval fun i => if i = 0 then 0 else 1
  fun he => by simpa [e, u, v] using congrArg e he

theorem split_zero {f g : Q}
    (h : 0 = v*(1+u)*f + (1+v)*g) (h' : 0 = u*(1+v)*f + (1+u)*g) :
    f = 0 ∧ g = 0 :=
  ⟨(mul_eq_zero.mp (show (v*(1+u)*(1+u) - u*(1+v)*(1+v))*f = 0 by
    linear_combination -(1+u)*h + (1+v)*h')).resolve_left det_ne,
   (mul_eq_zero.mp (show (v*(1+u)*(1+u) - u*(1+v)*(1+v))*g = 0 by
    linear_combination u*(1+v)*h - v*(1+u)*h')).resolve_left det_ne⟩

theorem components_start : Starts 4 jp ∧ Starts 4 jt :=
  let low (k : ℕ) (hk : k < 4) : coeff k jp = 0 ∧ coeff k jt = 0 :=
    let hp : Pos (k-1) (small k) := by simp [small, Nat.not_le_of_gt hk, Pos.zero]
    let h := (split_exists k).choose_spec.2.2 hp
    let e := split_zero (((L_start starts_S 0 u) k hk).symm.trans h.1)
      (((L_start starts_S 1 v) k hk).symm.trans h.2)
    by simpa only [jp, jt, coeff_mk] using e
  ⟨fun k hk => (low k hk).1, fun k hk => (low k hk).2⟩

theorem quad_order (ha : Starts 4 a) (hb : Starts 4 b) : Starts 8 (quad a b) :=
  starts_add (starts_add ((starts_pow ha 2).left _) (starts_mul (ha.left _) hb))
    ((starts_pow hb 2).left _)

theorem quad_cut (n : ℕ) : Agree (n+4) sq (quad (cut n jp) (cut n jt)) :=
  let ha := components_start.1
  let hb := components_start.2
  let hp := Agree.cut_eq n jp
  let ht := Agree.cut_eq n jt
  let d {f : PS} (hf : Starts 4 f) : Agree (n+4) (f^2) (cut n f ^ 2) :=
    let e := Agree.cut_eq n f
    by simpa only [pow_two] using (e.delay hf).trans (e.delayLeft (hf.cut_eq n))
  let hpt := ((hp.left k1).delay hb).trans (ht.delayLeft ((ha.cut_eq n).left k1))
  (((d ha).left _).add hpt).add ((d hb).left _)

end
end SimpleTwoSided.Formal.G21L3
