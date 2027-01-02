import Signed
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

namespace SimpleTwoSided.G21
open MvPolynomial Bridge
noncomputable section

abbrev T := MvPolynomial (Fin 3) ℚ
def wt : Fin 3 → ℕ := ![2,1,1]
def subst3 : T →+* Q := eval₂Hom C ![p,y,z]

def pack (k : ℕ) (f : ℕ → ℕ → ℚ) : T :=
  ∑ i ∈ Finset.range (k+1), ∑ j ∈ Finset.range (k+1),
    if 2*i+j ≤ k then C (f i j) * (X 0 ^ i * X 1 ^ j * X 2 ^ (k-2*i-j)) else 0

theorem weight3 (d : Fin 3 →₀ ℕ) :
    Finsupp.weight wt d = 2*d 0 + d 1 + d 2 := by
  simp [Finsupp.weight_eq_sum, Fin.sum_univ_succ, wt, Nat.mul_comm, Nat.add_assoc]

theorem monomial3 (d : Fin 3 →₀ ℕ) (r : ℚ) :
    monomial d r = C r * (X 0 ^ d 0 * X 1 ^ d 1 * X 2 ^ d 2) := by
  simp [monomial_eq, d.prod_fintype (fun i n => (X i : T) ^ n) (fun _ => pow_zero _),
    Fin.prod_univ_succ, mul_assoc]

theorem eval_pack (k : ℕ) (f : ℕ → ℕ → ℚ) :
    subst3 (pack k f) = ratExpansion k f := by
  simp [subst3, pack, ratExpansion, map_sum, apply_ite, lift_basis]

theorem pack_add (k : ℕ) (f g : ℕ → ℕ → ℚ) :
    pack k (fun a b => f a b + g a b) = pack k f + pack k g :=
  by simp only [pack, ← Finset.sum_add_distrib, map_add, add_mul, ite_add_ite, add_zero]

theorem pack_single {k : ℕ} (d : Fin 3 →₀ ℕ) (r : ℚ) (h : Finsupp.weight wt d = k) :
    pack k (fun i j => if i=d 0 ∧ j=d 1 then r else 0) = monomial d r :=
  have hw := (weight3 d).symm.trans h
  have hv : 2*d 0 + d 1 ≤ k := by omega
  have hl : k - 2*d 0 - d 1 = d 2 := by omega
  have hi : d 0 ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  have hj : d 1 ∈ Finset.range (k+1) := Finset.mem_range.mpr (by omega)
  (Finset.sum_eq_single_of_mem (d 0) hi (f := fun i =>
    ∑ j ∈ Finset.range (k+1), if 2*i+j ≤ k then
      C (if i=d 0 ∧ j=d 1 then r else 0) * (X 0 ^ i * X 1 ^ j * X 2 ^ (k-2*i-j) : T) else 0)
    (fun a _ ha => by simp [ha])).trans
    ((Finset.sum_eq_single_of_mem (d 1) hj (fun b _ hb => by simp [hb])).trans
      (by simp [hv, hl, monomial3]))

def triple (k i j : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j + Finsupp.single 2 (k-2*i-j)

theorem triple_eq {k i j : ℕ} {d : Fin 3 →₀ ℕ} (hd : Finsupp.weight wt d = k) :
    d = triple k i j ↔ i=d 0 ∧ j=d 1 :=
  have hw := (weight3 d).symm.trans hd
  have he : d 2 = k-2*d 0-d 1 := by omega
  ⟨fun h => ⟨by simp [h, triple],
             by simp [h, triple]⟩,
   fun h => Finsupp.ext fun a =>
     if h0 : a=0 then by simp [h0, triple, h.1]
     else if h1 : a=1 then by simp [h1, triple, h.2]
     else
       have h2 : a=2 := by omega
       by simp [h2, triple, h.1, h.2, he]⟩

def read3 (k : ℕ) (F : T) (i j : ℕ) := coeff (triple k i j) F

theorem pack_read {k : ℕ} {F : T} (hw : IsWeightedHomogeneous wt F k) :
    pack k (read3 k F) = F :=
  IsWeightedHomogeneous.induction_on (motive := fun P _ => pack k (read3 k P) = P)
    (by simp [pack, read3])
    (fun A B _ _ ha hb =>
      have eq : read3 k (A+B) = fun i j => read3 k A i j + read3 k B i j :=
        funext fun i => funext fun j => coeff_add _ _ _
      (congrArg (pack k) eq).trans ((pack_add _ _ _).trans (congrArg₂ (· + ·) ha hb)))
    (fun d r hd =>
      have eq : read3 k (monomial d r) = fun i j => if i=d 0 ∧ j=d 1 then r else 0 :=
        funext fun i => funext fun j => by simp only [read3, coeff_monomial, triple_eq hd]
      (congrArg (pack k) eq).trans (pack_single d r hd)) hw

theorem represented {k : ℕ} {F : T} (h : IsWeightedHomogeneous wt F k) :
    ∃ f, pack k f = F :=
  ⟨_, pack_read h⟩

theorem pack_congr {k : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ i j, 2*i+j ≤ k → f i j = g i j) : pack k f = pack k g :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    if hij : 2*i+j ≤ k then by simp [hij, h i j hij] else by simp [hij]

/-- The independent variables in order are p, y, z. -/
theorem subst3_injective (k : ℕ) :
    Set.InjOn subst3 {F : T | IsWeightedHomogeneous wt F k} :=
  fun _ hF _ hG he =>
    let ⟨f,hf⟩ := represented hF
    let ⟨g,hg⟩ := represented hG
    have e : ratExpansion k f = ratExpansion k g :=
      calc
        _ = subst3 (pack k f) := (eval_pack k f).symm
        _ = _ := congrArg subst3 hf
        _ = _ := he
        _ = subst3 (pack k g) := congrArg subst3 hg.symm
        _ = _ := eval_pack k g
    hf.symm.trans ((pack_congr (rat_unique e)).trans hg)

#print axioms represented
#print axioms subst3_injective

/-- Without the weight restriction, z and 1+p already collide. -/
theorem cross_weight : ¬ Function.Injective subst3 :=
  fun hinj =>
    have h : (X 2 : T) = 1 + X 0 :=
      hinj (by simp [subst3, z])
    have bad : (0 : ℚ) = 1 := by
      simpa using congrArg (eval (fun _ => (0 : ℚ))) h
    zero_ne_one bad

#print axioms cross_weight
end
end SimpleTwoSided.G21
