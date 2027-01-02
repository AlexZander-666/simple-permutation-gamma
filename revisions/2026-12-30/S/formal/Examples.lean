import Absorption

/- Internal G21L2 checks. All series and all enumerators below are those
   of the supplied development. Only x-degrees through six are needed. -/
namespace SimpleTwoSided.Examples
noncomputable section
open Formal PowerSeries

variable {a b : PS} {m n : ℕ}

theorem productStarts (ha : Starts m a) (hb : Starts n b) : Starts (m+n) (a*b) :=
  X_pow_dvd_iff.mp ((pow_add (X : PS) m n).symm ▸
    mul_dvd_mul (X_pow_dvd_iff.mpr ha) (X_pow_dvd_iff.mpr hb))

theorem addStarts (ha : Starts n a) (hb : Starts n b) : Starts n (a+b) :=
  fun k hk => (map_add (coeff k) a b).trans
    ((congrArg₂ (· + ·) (ha k hk) (hb k hk)).trans (zero_add _))

theorem strip (n : ℕ) (c : PS) : coeff n (X^n*c) = constantCoeff c :=
  (congrArg (fun k => coeff k (X^n*c)) (zero_add n).symm).trans
    ((coeff_X_pow_mul c n 0).trans (coeff_zero_eq_constantCoeff_apply c))

theorem leading (a : PS) (hb : Starts n b) :
    coeff n (a*b) = constantCoeff a * coeff n b :=
  let ⟨c, hc⟩ := X_pow_dvd_iff.mpr hb
  by rw [hc, mul_left_comm a, strip, strip, map_mul]

/-- Parameter derivatives leave the initial gap unchanged. -/
theorem gapL (i : Fin 2) (q : Q) : Starts 4 (L i q S) :=
  fun k hk => by simp only [coeff_L, starts_S k hk, map_zero, mul_zero, add_zero]

def cross : PS := mix (L 0 u S) (L 1 v S)
theorem gapCross : Starts 4 cross :=
  addStarts ((addStarts (gapL 0 u) (gapL 1 v)).left _)
    ((addStarts ((gapL 0 u).left _) ((gapL 1 v).left _)).left _)

def invDen : PS := invOfUnit den 1
def purePart : PS := invDen * (C p * X^4 * base0)
def mixedPart : PS := invDen * (C p * X^2 * cross)
def feedback : PS := A^2 * dx S * Z
def diffPart : PS := C p * X^4 * base1 * dx S
def squarePart : PS := C p * A^2 * (L 0 u S * L 1 v S)

theorem gapFeedback : Starts 7 feedback :=
  productStarts (starts_S.deriv.left (A^2)) starts_Z
theorem gapDiff : Starts 7 diffPart :=
  productStarts (((Starts.xpow 4).left (C p)).mul base1) starts_S.deriv
theorem gapSquare : Starts 8 squarePart :=
  (productStarts (gapL 0 u) (gapL 1 v)).left _
theorem gapMixed : Starts 6 mixedPart :=
  (productStarts ((Starts.xpow 2).left (C p)) gapCross).left _

theorem inverse : invDen * den = 1 :=
  invOfUnit_mul den 1 (by simp [den])

/-- The original block identity supplies the only hypothesis of reduced. -/
theorem splitZ :
    Z = invDen*feedback + purePart + invDen*diffPart + mixedPart + invDen*squarePart := by
  simpa only [← mul_assoc invDen den, inverse, one_mul, mul_add, feedback,
    purePart, diffPart, mixedPart, squarePart, cross] using
      congrArg (invDen * ·) (reduced Blocks.main)

/-- One truncation covers all the example rows. -/
theorem lowZ : Agree 7 Z (purePart + mixedPart) :=
  fun k hk => by
    simp only [splitZ, map_add, (gapFeedback.left invDen) k hk,
      (gapDiff.left invDen) k hk, (gapSquare.left invDen) k (Nat.lt_succ_of_lt hk),
      zero_add, add_zero]

theorem invStep : invDen = 1 + invDen * loss :=
  eq_add_of_sub_eq (by simpa only [den_loss, mul_sub, mul_one] using inverse)

theorem unitInv : constantCoeff invDen = 1 :=
  (constantCoeff_invOfUnit den 1).trans (congrArg (fun w : Qˣ => (w : Q)) inv_one)

theorem invRow (n : ℕ) :
    coeff n invDen = (if n=0 then 1 else 0) +
      (coeff n (invDen*(4*C p)*X^2) + coeff n (invDen*(2*C p*C z)*X^3)
      + coeff n (invDen*(C p^2)*X^4)) := by
  simpa only [loss, mul_add, ← mul_assoc invDen _ (X^_), map_add, coeff_one] using
    congrArg (coeff n) invStep

theorem inv1 : coeff 1 invDen = 0 :=
  (invRow 1).trans (by simp [coeff_mul_X_pow'])

theorem inv2 : coeff 2 invDen = 4*p :=
  (invRow 2).trans (by simp [coeff_mul_X_pow', unitInv, map_ofNat])

theorem pureShape : purePart =
    C p * ((invDen*C y + (invDen*C (4*p))*X + (invDen*C (p*z))*X^2)*X^4) := by
  simp only [purePart, base0, map_mul, map_ofNat]
  ring

theorem pureRow (n : ℕ) :
    coeff (n+4) purePart = p * (coeff n invDen*y +
      (if 1 ≤ n then coeff (n-1) invDen*(4*p) else 0) +
      (if 2 ≤ n then coeff (n-2) invDen*(p*z) else 0)) := by
  rw [pureShape, coeff_C_mul, coeff_mul_X_pow, map_add, map_add,
    ← pow_one (X : PS), coeff_mul_X_pow', pow_one, coeff_mul_X_pow',
    coeff_mul_C, coeff_mul_C, coeff_mul_C]

theorem pure4 : coeff 4 purePart = p*y :=
  (pureRow 0).trans (by simp [unitInv])

theorem pure5 : coeff 5 purePart = 4*p^2 :=
  (pureRow 1).trans (by simp [inv1, unitInv]; ring)

theorem pure6 : coeff 6 purePart = p^2*z + 4*p^2*y :=
  (pureRow 2).trans (by simp [inv1, inv2, unitInv]; ring)

theorem step (n : ℕ) (hn : n+1 < 7) :
    coeff (n+1) S = coeff (n+1) purePart + coeff (n+1) mixedPart +
      linear n (coeff n S) := by
  simpa only [Z, map_sub, coeff_B, map_add, sub_eq_iff_eq_add] using lowZ (n+1) hn

theorem s4 : coeff 4 S = p*y :=
  (step 3 (by decide)).trans (by
    rw [pure4, gapMixed 4 (by decide), starts_S 3 (by decide), Bridge.linear_zero,
      add_zero, add_zero])

theorem scaled4 : 5 * linear 4 (p*y) = 10*p^2 := by
  have h := Bridge.formula 4 1 1 0 rfl
  norm_num [Bridge.lead, Bridge.lower, Bridge.low1, Bridge.low2] at h
  exact h.trans (by ring)

theorem lin5 : linear 5 (6*p^2) = 2*p^2*z + 4*p^2*y := by
  have h := Bridge.formula 5 2 0 0 rfl
  have h' := Bridge.linear_nat 5 6 (p^2)
  norm_num [Bridge.lead, Bridge.lower, Bridge.low1, Bridge.low2] at h h'
  exact h'.trans (h.trans (by ring))

theorem lin4 : linear 4 (p*y) = 2*p^2 :=
  mul_left_cancel₀ (by norm_num : (5 : Q) ≠ 0) (scaled4.trans (by ring))

theorem s5 : coeff 5 S = 6*p^2 :=
  (step 4 (by decide)).trans (by rw [pure5, gapMixed 5 (by decide), s4, lin4]; ring)

/-- The two parameter derivatives at the first nonzero degree. -/
theorem left4 : coeff 4 (L 0 u S) = v*(1+u)*y + (1+v)*p := by
  simp [-coeff_S, coeff_L, s4, p, y, u, v,
    MvPolynomial.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  ring

theorem right4 : coeff 4 (L 1 v S) = u*(1+v)*y + (1+u)*p := by
  simp [-coeff_S, coeff_L, s4, p, y, u, v,
    MvPolynomial.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  ring

theorem cross4 : coeff 4 cross = (y*z+4*p)*y + 2*(z+y)*p := by
  rw [cross, mix, map_add, leading _ (addStarts (gapL 0 u) (gapL 1 v)),
    leading _ (addStarts ((gapL 0 u).left (C u)) ((gapL 1 v).left (C v))),
    map_add, map_add, coeff_C_mul, coeff_C_mul, left4, right4]
  simp [z, p, y]
  ring

theorem mixed6 : coeff 6 mixedPart = p*y^2*z + 2*p^2*z + 6*p^2*y := by
  rw [mixedPart, leading _ (productStarts ((Starts.xpow 2).left (C p)) gapCross),
      unitInv, one_mul, mul_assoc, coeff_C_mul, coeff_X_pow_mul cross 2 4, cross4]
  ring

/-- Each contribution, including the operator applied to the actual
    coefficient of S, in the order of the length-six table. -/
theorem table6 :
    linear 5 (coeff 5 S) = 2*p^2*z + 4*p^2*y ∧
    coeff 6 purePart = p^2*z + 4*p^2*y ∧
    coeff 6 mixedPart = p*y^2*z + 2*p^2*z + 6*p^2*y :=
  ⟨(congrArg (linear 5) s5).trans lin5, pure6, mixed6⟩

theorem s6 : coeff 6 S = p*y^2*z + 5*p^2*z + 14*p^2*y :=
  (step 5 (by decide)).trans (by rw [table6.1, table6.2.1, table6.2.2]; ring)

theorem fromCoeff {k : ℕ} (hk : 4 ≤ k) (f : P) (h : coeff k S = liftP f) :
    enumerator k = f :=
  Bridge.lift_injective ((show liftP (enumerator k) = coeff k S by
    rw [coeff_S, small, if_pos hk, enumQ]).trans h)

/-- Polynomial identities in exactly the semiring of Claim.lean. -/
theorem enumerator_four : enumerator 4 = (s*t)*(s+t) :=
  fromCoeff (by decide) _ (s4.trans (by simp [p, y, u, v, liftP, s, t]))

theorem enumerator_five : enumerator 5 = 6*(s*t)^2 :=
  fromCoeff (by decide) _ (s5.trans (by simp [p, u, v, liftP, s, t, map_ofNat]))

theorem enumerator_six : enumerator 6 =
    (s*t)*(s+t)^2*(1+s*t) + 5*(s*t)^2*(1+s*t) + 14*(s*t)^2*(s+t) :=
  fromCoeff (by decide) _ (s6.trans (by simp [z, p, y, u, v, liftP, s, t, map_ofNat]))

def at23 : P →+* ℕ := MvPolynomial.eval (fun i => if i = 0 then 2 else 3)

theorem value_four : at23 (enumerator 4) = 30 := by
  norm_num [enumerator_four, at23, s, t]

theorem values_six :
    at23 ((s*t)*(s+t)^2*(1+s*t)) = 1050 ∧
    at23 (5*(s*t)^2*(1+s*t)) = 1260 ∧
    at23 (14*(s*t)^2*(s+t)) = 2520 := by
  norm_num [at23, s, t]

theorem value_six : at23 (enumerator 6) = 4830 := by
  rw [enumerator_six, map_add, map_add, values_six.1, values_six.2.1, values_six.2.2]

#print axioms productStarts
#print axioms addStarts
#print axioms strip
#print axioms leading
#print axioms gapL
#print axioms gapCross
#print axioms gapFeedback
#print axioms gapDiff
#print axioms gapSquare
#print axioms gapMixed
#print axioms inverse
#print axioms splitZ
#print axioms lowZ
#print axioms invStep
#print axioms unitInv
#print axioms invRow
#print axioms inv1
#print axioms inv2
#print axioms pureShape
#print axioms pureRow
#print axioms pure4
#print axioms pure5
#print axioms pure6
#print axioms step
#print axioms s4
#print axioms scaled4
#print axioms lin5
#print axioms lin4
#print axioms s5
#print axioms left4
#print axioms right4
#print axioms cross4
#print axioms mixed6
#print axioms table6
#print axioms s6
#print axioms fromCoeff
#print axioms enumerator_four
#print axioms enumerator_five
#print axioms enumerator_six
#print axioms value_four
#print axioms values_six
#print axioms value_six

end
end SimpleTwoSided.Examples
