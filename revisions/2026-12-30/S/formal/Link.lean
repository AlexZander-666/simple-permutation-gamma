import Support
import Weighted

namespace SimpleTwoSided.G21
open MvPolynomial Bridge
noncomputable section

abbrev ZPoly := MvPolynomial (Fin 2) ℤ
def fromNat : P →+* ZPoly := MvPolynomial.map (Nat.castRingHom ℤ)
def toRat : ZPoly →+* Q := MvPolynomial.map (Int.castRingHom ℚ)

theorem throughZ (F : P) : toRat (fromNat F) = liftP F :=
  (MvPolynomial.map_map _ _ F).trans
    (congrArg (fun f : ℕ →+* ℚ => MvPolynomial.map f F) (Subsingleton.elim _ _))

theorem toRat_inj : Function.Injective toRat :=
  MvPolynomial.map_injective _ (fun _ _ h => Rat.intCast_inj.mp h)

def intExpansion (k : ℕ) (f : ℕ → ℕ → ℤ) : ZPoly :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    if 2*i+j ≤ k then C (f i j) * fromNat (basis (k+1) i j) else 0

theorem toRat_sum (k : ℕ) (f : ℕ → ℕ → ℤ) :
    toRat (intExpansion k f) = ratExpansion k (castZ f) :=
  have cast (r : ℤ) : toRat (C r) = C (r : ℚ) := MvPolynomial.map_C _ _
  by simp only [intExpansion, map_sum, apply_ite toRat, map_zero, map_mul, cast,
      throughZ, ratExpansion, castZ]

theorem intExpansion_unique {k : ℕ} {f g : ℕ → ℕ → ℤ}
    (he : intExpansion k f = intExpansion k g) :
    ∀ i j, 2*i+j ≤ k → f i j = g i j :=
  int_unique ((toRat_sum k f).symm.trans ((congrArg toRat he).trans (toRat_sum k g)))

theorem integer_identity (n : ℕ) :
    fromNat (enumerator n) = intExpansion (n-1) (gammaZ n) :=
  toRat_inj ((throughZ _).trans ((enum_signed n).trans (toRat_sum _ _).symm))

def atPair (d e : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 d + Finsupp.single 1 e

theorem cell_atPair (d e : ℕ) (F : Q) :
    cell d e F = coeff (atPair d e) F :=
  by simpa [atPair, Finsupp.single_apply] using cell_coeff (atPair d e) F

/-- Arbitrary signed integer polynomial, with square symmetry checked after
    the injective scalar embedding. Coefficients are recovered in ℤ itself. -/
theorem integer_square {k : ℕ} {F : ZPoly} (h : Square k (toRat F)) :
    F = intExpansion k (solve (lowerZ k) (fun i j => coeff (atPair i (i+j)) F)) :=
  let D := fun i j => coeff (atPair i (i+j)) F
  have hd (i j : ℕ) (_ : 2*i+j ≤ k) : probeQ i j (toRat F) = (D i j : ℚ) :=
    (cell_atPair i (i+j) _).trans (coeff_map _ F _)
  toRat_inj ((fullZ h D hd).trans (toRat_sum _ _).symm)

theorem pack_weight (k : ℕ) (f : ℕ → ℕ → ℚ) : IsWeightedHomogeneous wt (pack k f) k :=
  IsWeightedHomogeneous.sum _ _ _ fun i _ => IsWeightedHomogeneous.sum _ _ _ fun j _ =>
    if h : 2*i+j ≤ k then
      have hw : i • wt 0 + j • wt 1 + (k-2*i-j) • wt 2 = k :=
        have e : i*2 + j*1 + (k-2*i-j)*1 = k := by omega
        by simpa [wt] using e
      have hp := ((((isWeightedHomogeneous_X ℚ wt 0).pow i).mul
        ((isWeightedHomogeneous_X ℚ wt 1).pow j)).mul
        ((isWeightedHomogeneous_X ℚ wt 2).pow (k-2*i-j))).C_mul (f i j)
      by simpa only [hw, if_pos h] using hp
    else by simpa only [if_neg h] using isWeightedHomogeneous_zero ℚ wt k

def signedLift (n : ℕ) : T := pack (n-1) (castZ (gammaZ n))

theorem signedLift_spec (n : ℕ) :
    IsWeightedHomogeneous wt (signedLift n) (n-1) ∧ subst3 (signedLift n) = enumQ n :=
  ⟨pack_weight _ _, (eval_pack _ _).trans (enum_signed n).symm⟩

theorem identify_lift {n : ℕ} {F : T}
    (hw : IsWeightedHomogeneous wt F (n-1)) (he : subst3 F = enumQ n) :
    F = signedLift n :=
  subst3_injective (n-1) hw (signedLift_spec n).1 (he.trans (signedLift_spec n).2.symm)

theorem identify_coeff {n : ℕ} {f : ℕ → ℕ → ℚ}
    (he : subst3 (pack (n-1) f) = enumQ n) :
    ∀ i j, 2*i+j ≤ n-1 → f i j = (gammaZ n i j : ℚ) :=
  rat_unique ((eval_pack _ _).symm.trans (he.trans (enum_signed n)))

/-- The only input about positivity here is a same-weight rational witness. -/
theorem gammaZ_nonnegative {n : ℕ} (h : Pos (n-1) (enumQ n)) :
    ∀ i j, 2*i+j ≤ n-1 → 0 ≤ gammaZ n i j :=
  let ⟨f,hf,he⟩ := cone h
  fun i j hij =>
    have hq : (0 : ℚ) ≤ (gammaZ n i j : ℚ) :=
      (hf i j).trans (rat_unique (he.symm.trans (enum_signed n)) i j hij).le
    by exact_mod_cast hq

#print axioms intExpansion_unique
#print axioms integer_identity
#print axioms integer_square
#print axioms signedLift_spec
#print axioms identify_lift
#print axioms identify_coeff
#print axioms gammaZ_nonnegative
end
end SimpleTwoSided.G21
