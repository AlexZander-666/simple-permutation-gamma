import G21HTriangle
import G21T
import Four
import G21KDelta
import G21N

namespace SimpleTwoSided.Seat
noncomputable section
open RunWord Examples Formal
-- Every displayed numeral in a word is shifted by one, including run labels.
def word (π : Equiv.Perm (Fin 4)) :=
  (code π 0 + 1, code π 1 + 1, code π 2 + 1, code π 3 + 1)
def cuts (π : Equiv.Perm (Fin 4)) :=
  (code π 0 > code π 1, code π 1 > code π 2, code π 2 > code π 3)
theorem rowA : word first = (2,1,2,1) ∧ cuts first = (True,False,True) := by
  refine ⟨rfl, ?_⟩
  change ((1:ℕ)>0, (0:ℕ)>1, (1:ℕ)>0) = _
  simp
theorem rowB : word first.symm = (2,3,1,2) ∧ cuts first.symm = (False,True,False) := by
  refine ⟨rfl, ?_⟩
  change ((1:ℕ)>2, (2:ℕ)>0, (0:ℕ)>1) = _
  simp

theorem path (a b : ℕ) (ha : 1 ≤ a) (hb : b ≤ 4) (h : a < b) :
    a+1 ≠ b ↔ (a=2 ∧ b=4) ∨ (a=1 ∧ b=4) ∨ (a=1 ∧ b=3) := by omega

def alt : Equiv.Perm (Fin 4) := (Equiv.swap 1 3).trans (Equiv.swap 1 2)
theorem contrast :
    (alt 0, alt 1, alt 2, alt 3) = (0,3,1,2) ∧ word alt = (1,2,2,1) ∧
    desc alt = 1 ∧ ¬ simple alt := by
  refine ⟨rfl, rfl, (desc_drops alt).trans rfl, fun h => ?_⟩
  exact code_no_adjacent alt (by decide) h (i:=1) (by decide) rfl

def left : Equiv.Perm (Fin 5) :=
  ((Equiv.swap 1 2).trans (Equiv.swap 1 4)).trans (Equiv.swap 1 3)
def right : Equiv.Perm (Fin 5) :=
  ((Equiv.swap 0 1).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 2)
def five (π : Equiv.Perm (Fin 5)) :=
  (code π 0 + 1, code π 1 + 1, code π 2 + 1, code π 3 + 1, code π 4 + 1)
def interval4 (π : Equiv.Perm (Fin 5)) (a : ℕ) :=
  ∀ i : Fin 5, a ≤ i.val ∧ i.val < a+4 ↔ a ≤ (π i).val ∧ (π i).val < a+4
theorem leftTest :
    (left 0, left 1, left 2, left 3, left 4) = (0,2,4,1,3) ∧
    five left = (1,2,1,2,1) ∧ desc left = 1 ∧ desc left.symm = 2 ∧
    interval4 left 1 ∧ ¬ simple left := by
  have e : interval4 left 1 := by intro i; fin_cases i <;> decide
  exact ⟨rfl, rfl, (desc_drops left).trans rfl, (desc_drops left.symm).trans rfl,
    e, fun h => h 1 1 4 (by decide) (by decide) (by decide) (by decide) e⟩
theorem rightTest :
    (right 0, right 1, right 2, right 3, right 4) = (1,3,0,2,4) ∧
    five right = (2,1,2,1,2) ∧ desc right = 1 ∧ desc right.symm = 2 ∧
    interval4 right 0 ∧ ¬ simple right := by
  have e : interval4 right 0 := by intro i; fin_cases i <;> decide
  exact ⟨rfl, rfl, (desc_drops right).trans rfl, (desc_drops right.symm).trans rfl,
    e, fun h => h 0 0 4 (by decide) (by decide) (by decide) (by decide) e⟩

theorem edgeLoss (π : Equiv.Perm (Fin 5)) (hd : desc π = 1) (he : desc π.symm = 2) :
    (desc π + 1)*(desc π.symm + 1) = 6 ∧
    ((desc π : ℤ) + 1)*(desc π.symm + 1 : ℤ) - 5 - 2 = -1 := by
  rw [hd,he]; decide
theorem noGlobal : ¬Function.Injective G21.subst3 := by
  intro h
  have e : (MvPolynomial.X 2 : G21.T) = 1 + MvPolynomial.X 0 :=
    h (by simp [G21.subst3, z])
  have q := congrArg (MvPolynomial.eval (fun _ => (0:ℚ))) e
  simp at q

theorem offTriangle : ∃ g h : ℕ → ℕ → ℕ, enumerator 1 = expansion 1 g ∧
    enumerator 1 = expansion 1 h ∧ g ≠ h := by
  refine ⟨fun _ _ => 1, fun i _ => i+1, ?_, ?_, ?_⟩
  · simp [Bridge.enumerator_one, expansion, basis]
  · simp [Bridge.enumerator_one, expansion, basis]
  · intro e
    have q := congrFun (congrFun e 1) 0
    contradiction

theorem fullFour : allQ 4 = z^3 + 7*p*z + p*y := by
  have a : allQ 2 = z := by
    have e := Grid.main 1
    rw [all_subsingleton 1] at e
    apply mul_left_cancel₀ (show ((1:ℕ):Q)+1 ≠ 0 by norm_num)
    rw [e]
    simp [du,dv,z]
  have b : allQ 3 = 1 + 4*p + p^2 := by
    have e := Grid.main 2
    rw [a] at e
    apply mul_left_cancel₀ (show ((2:ℕ):Q)+1 ≠ 0 by norm_num)
    rw [e]
    norm_num [du,dv,z,p,u,v,MvPolynomial.pderiv_X,MvPolynomial.pderiv_mul]; ring
  have h4 (i : Fin 2) : MvPolynomial.pderiv i (4:Q) = 0 := by simpa using (MvPolynomial.pderiv i (R:=ℚ)).map_natCast 4
  have h2 (i : Fin 2) : MvPolynomial.pderiv i (2:Q) = 0 := by simpa using (MvPolynomial.pderiv i (R:=ℚ)).map_natCast 2
  have e := Grid.main 3
  rw [b] at e
  apply mul_left_cancel₀ (show ((3:ℕ):Q)+1 ≠ 0 by norm_num)
  rw [e]
  norm_num [du,dv,z,y,p,u,v,MvPolynomial.pderiv_X,MvPolynomial.pderiv_mul,
    MvPolynomial.pderiv_pow, h4, h2]; ring

theorem comparison (n : ℕ) (f : Q) :
    ((n:Q)+1)*(linear n f + 2*z*f) =
    ((n:Q)+1) * (1+n*p) * f +
    u*(1-u)*(1+n*v)*du f + v*(1-v)*(1+n*u)*dv f +
    p*((1-u)*(1-v))*du (dv f) := by
  rw [mul_add, linear_scale]
  unfold D moment z p
  ring

theorem inverseUnique (h : PS) (hz : PowerSeries.constantCoeff h = 0)
    (he : comp hz F = PowerSeries.X) : h = H := by
  have e := congrArg (comp hz) HF
  rw [comp_X] at e
  rw [← e, comp_apply, comp_apply, PowerSeries.subst_comp_subst_apply
    (PowerSeries.HasSubst.of_constantCoeff_zero' F_zero)
    (PowerSeries.HasSubst.of_constantCoeff_zero' hz), ← comp_apply hz, he,
    PowerSeries.X_subst]

open PowerSeries
theorem inverseRelation : H = R - S := H_eq Blocks.main

theorem gridCoeff (n a b : ℕ) :
    Grid.T (Grid.w (n+1) a) (Grid.w (n+1) b) (allQ n) =
      (Nat.choose ((a+1)*(b+1)+n-1) n : ℚ) := by rw [Grid.T_grid, Nat.multichoose_eq]

theorem inverseRec : H = X + B H - C p * (L 0 u H * L 1 v H) * W := by
  linear_combination W * inverse_equation - (H-X-B H)*Wr

theorem raw : S = B S + (R-X-B R) +
    C p * ((L 0 u R - L 0 u S) * (L 1 v R - L 1 v S)) * W ∧
    W * (dx R - dx S) = 1 := by
  have e := inverseRec
  have h := Wr
  rw [inverseRelation, B_sub, L_sub, L_sub] at e
  rw [inverseRelation, map_sub] at h
  exact ⟨by linear_combination -e, h⟩

theorem correctionFour : coeff 4 (R-X-B R) = -p*z := by
  rw [show 4=1+3 by decide, R_tail]
  norm_num [z]; ring

theorem oneLinear : linear 1 1 = -z := by
  simp [linear, moment, du, dv, z]
  ring

theorem linearP (m : ℕ) :
    linear (m+1) (p^m) = -p^(m+1) + ((m:Q)-1)*p^m := by
  have h := linear_negp m
  have e (a : Q) : linear (m+1) (-a) = -linear (m+1) a := by
    simp [linear,moment,du,dv]; ring
  rcases Nat.even_or_odd m with h₀ | h₀
  · rw [h₀.neg_pow] at h
    rw [h,pow_succ]; ring
  · rw [h₀.neg_pow, e] at h
    rw [pow_succ]; linear_combination -h

theorem linearOne (m : ℕ) : linear m 1 = -1+((m:Q)-2)*p := by
  simpa only [pow_zero,mul_one,sub_eq_neg_add] using linear_const m 0

theorem gainBoth (i a c b r : ℕ) :
    (i+a+b+1)*(i+c+b+1) = (i+1)*(i+(a+c)+1) + a*c + b*(2*i+(a+c)+2+b) ∧
    (i+a+b+1)*(i+a+r+1) = (i+1)*(i+(b+r)+1) + b*r + a*(2*i+(b+r)+2+a) := by
  constructor <;> ring

theorem legalSupport {n : ℕ} (hn : 4 ≤ n) {g : ℕ → ℕ → ℕ}
    (he : enumerator n = expansion n g) (i j : ℕ) (hij : 2*i+j ≤ n-1) (hg : g i j ≠ 0) :
    1 ≤ i ∧ n+2 ≤ (i+1)*(i+j+1) ∧ n ≤ (i+1)*(i+(n-1-2*i-j)+1) := by
  have h := Bridge.lift_expansion n g
  have h' : enumQ n = Bridge.ratExpansion (n-1) (fun i j => (g i j : ℚ)) := by
    rw [enumQ, he, h, Bridge.ratExpansion, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    simp only [Bridge.lift_basis, map_natCast]
  have hh := G21.rat_unique (h'.symm.trans (G21.enum_signed n)) i j hij
  apply G21.gammaZ_support hn i j hij
  intro hz
  rw [G21.castZ, hz, Int.cast_zero] at hh
  exact hg (Nat.cast_eq_zero.mp hh)

theorem tableActual :
    (∃ f : G21.T, MvPolynomial.IsWeightedHomogeneous G21.wt f 5 ∧
      G21.subst3 f = linear 5 (coeff 5 S) ∧ f = G21T.cols 0 2 4) ∧
    coeff 6 G21T.rationalPart = G21T.cols 0 1 4 ∧
    coeff 6 G21T.crossPart = G21T.cols 1 2 6 ∧ coeff 6 G21F.G = G21T.cols 1 5 14 :=
  ⟨⟨_, G21T.cols_wt 0 2 4, G21T.linear_row.trans
    (congrArg (linear 5) (coeff_S 5).symm), rfl⟩,
    G21T.rational_row, G21T.cross_row, G21T.total_row⟩

open Blocks
theorem intervalFiber {n k : ℕ} {σ : Blocks.Perm n} {τ : Blocks.Perm k}
    (A : Blocks.Proj σ τ) (hs : simple τ) (hk : 4 ≤ k)
    {a b d : ℕ} (hd : 1 ≤ d) (hl : d < n) (ha : a+d ≤ n) (hb : b+d ≤ n)
    (h : ∀ i, inside a d i ↔ inside b d (σ i)) (x y : Fin n)
    (hx : inside a d x) (hy : inside a d y) : A.f x = A.f y := by
  by_cases one : d = 1
  · have e : x = y := by
      unfold inside at hx hy
      apply Fin.ext
      omega
    exact congrArg A.f e
  have h2 : 2 ≤ d := by omega
  let f := compress a d h2 ha
  let g := compress b d h2 hb
  have rel (i j : Fin n) : f i = f j ↔ g (σ i) = g (σ j) := by
    unfold f g
    rw [compress_eq, compress_eq, σ.injective.eq_iff, h i, h j]
  obtain ⟨ρ, e⟩ := induced f (g ∘ σ) (compress_surj a d h2 ha)
    ((compress_surj b d h2 hb).comp σ.surjective) rel
  let B : Blocks.Proj σ ρ := ⟨f,g,compress_mono _ _ _ _,compress_mono _ _ _ _,
    compress_surj _ _ _ _,compress_surj _ _ _ _,e⟩
  exact A.fiber_le B hs (by omega) (by omega) x y
    ((compress_eq a d h2 ha x y).mpr (Or.inr ⟨hx,hy⟩))

theorem fiberProper {n k : ℕ} {σ : Blocks.Perm n} {τ : Blocks.Perm k}
    (A : Blocks.Proj σ τ) (hk : 4 ≤ k) (x : Fin n) :
    (∃ y, A.f y ≠ A.f x) ∧
    ∀ y, A.f y = A.f x ↔ A.g (σ y) = A.g (σ x) := by
  constructor
  · obtain ⟨i,hi⟩ := A.sf ⟨0,by omega⟩
    obtain ⟨j,hj⟩ := A.sf ⟨1,by omega⟩
    by_cases h : A.f i = A.f x
    · exact ⟨j, by rw [← h,hi,hj]; exact fun e => by have := congrArg Fin.val e; contradiction⟩
    · exact ⟨i,h⟩
  · intro y
    rw [A.comm, A.comm, τ.injective.eq_iff]

-- The Taylor kernel in the T-transform, including label shortage.
def kernelSeries (k d : ℕ) : PowerSeries ℚ := mk fun a => Grid.w k a d

theorem kernelStep (k d : ℕ) :
    (1-X)*kernelSeries (k+1) d = kernelSeries k d := by
  apply PowerSeries.ext
  intro a
  rw [sub_mul, one_mul, map_sub, kernelSeries, kernelSeries, coeff_mk, coeff_mk]
  cases a with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul,
      Grid.w_succ, Grid.w_tail, add_zero, sub_zero]
  | succ a =>
    rw [coeff_succ_X_mul, coeff_mk, Grid.w_succ, Grid.w_pred, add_sub_cancel_right]

theorem kernelPower (k d : ℕ) :
    (1-X)^k * kernelSeries k d = X^d := by
  induction k with
  | zero =>
    rw [pow_zero,one_mul]
    apply PowerSeries.ext
    intro a
    simp [kernelSeries,Grid.w_zero,coeff_X_pow,eq_comm]
  | succ k ih => rw [pow_succ, mul_assoc, kernelStep, ih]

-- The natural representative of a fiber is the largest proper interval at x.
open Finset in
theorem fiberInterval {n k : ℕ} {σ : Blocks.Perm n} {τ : Blocks.Perm k}
    (A : Blocks.Proj σ τ) (hk : 4 ≤ k) (x : Fin n) :
    ∃ a b d : ℕ, 1 ≤ d ∧ d < n ∧ a+d ≤ n ∧ b+d ≤ n ∧
      (∀ i, A.f i = A.f x ↔ inside a d i) ∧
      (∀ i, inside a d i ↔ inside b d (σ i)) := by
  let I := univ.filter (fun i => A.f i = A.f x)
  let J := univ.filter (fun i => A.g i = A.g (σ x))
  have fi (i) : i ∈ I ↔ A.f i = A.f x := by simp [I]
  have fj (i) : i ∈ J ↔ A.g i = A.g (σ x) := by simp [J]
  have corr (i) : i ∈ I ↔ σ i ∈ J :=
    (fi i).trans (((fiberProper A hk x).2 i).trans (fj _).symm)
  have cc : I.card = J.card := by
    apply card_bij (fun i _ => σ i) (fun i hi => (corr i).mp hi)
      (fun _ _ _ _ e => σ.injective e)
    intro j hj
    obtain ⟨i,rfl⟩ := σ.surjective j
    exact ⟨i,(corr i).mpr hj,rfl⟩
  have hi : I.Nonempty := ⟨x,(fi x).mpr rfl⟩
  have hj : J.Nonempty := ⟨σ x,(fj _).mpr rfl⟩
  have proper : I ≠ univ := by
    obtain ⟨y,hy⟩ := (fiberProper A hk x).1
    exact fun e => hy ((fi y).mp (e.symm ▸ mem_univ y))
  have lt : I.card < n := by simpa using card_lt_card (ssubset_univ_iff.mpr proper)
  have ci : Set.OrdConnected (I : Set (Fin n)) := by
    constructor
    intro i h j l w hw
    exact (fi w).mpr (le_antisymm ((A.mf hw.2).trans_eq ((fi j).mp l))
      (((fi i).mp h).symm.trans_le (A.mf hw.1)))
  have cj : Set.OrdConnected (J : Set (Fin n)) := by
    constructor
    intro i h j l w hw
    exact (fj w).mpr (le_antisymm ((A.mg hw.2).trans_eq ((fj j).mp l))
      (((fj i).mp h).symm.trans_le (A.mg hw.1)))
  obtain ⟨a,ha,ea⟩ := interval_form I hi ci
  obtain ⟨b,hb,eb⟩ := interval_form J hj cj
  rw [← cc] at hb eb
  exact ⟨a,b,I.card,card_pos.mpr hi,lt,ha,hb,fun i => (fi i).symm.trans (ea i),
    fun i => (ea i).symm.trans ((corr i).trans (eb _))⟩

open G21F
theorem geomIndependent (k : ℕ) :
    coeff k (invOfUnit cc 1) =
      ∑ q ∈ Finset.range (k+1), coeff k ((1-cc)^q) := by
  have low : (X : Tri) ∣ 1-cc := by
    rw [X_dvd_iff]
    simp [cc]
  have ht : (X:Tri)^(k+1) ∣ (1-cc)^(k+1) * invOfUnit cc 1 :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd low (k+1)) _
  have h := X_pow_dvd_iff.mp ht k (by omega)
  have e := congrArg (fun r : Tri => r * invOfUnit cc 1)
    (mul_neg_geom_sum (1-cc) (k+1))
  rw [sub_sub_cancel, mul_right_comm, cc_unit, one_mul, sub_mul, one_mul] at e
  have r := congrArg (coeff k) e
  rw [map_sum,map_sub,h,sub_zero] at r
  exact r.symm

theorem jetDelay (n : ℕ) :
    (X:Tri)^n ∣ gp G - gp (G21F.trunc n G) ∧
    (X:Tri)^n ∣ gt G - gt (G21F.trunc n G) ∧
    (X:Tri)^(n-1) ∣ derivative G21.T G - derivative G21.T (G21F.trunc n G) := by
  refine ⟨X_pow_dvd_iff.mpr ?_,X_pow_dvd_iff.mpr ?_,X_pow_dvd_iff.mpr ?_⟩
  · intro k hk
    rw [gp,gp,part_trunc,map_sub,G21F.trunc,coeff_mk,if_pos hk,sub_self]
  · intro k hk
    rw [gt_trunc,map_sub,G21F.trunc,coeff_mk,if_pos hk,sub_self]
  · intro k hk
    rw [map_sub,coeff_derivative,coeff_derivative,G21F.trunc,coeff_mk,
      if_pos (show k+1<n by omega),sub_self]
theorem delayedTerms (n : ℕ) (hn : 5 ≤ n) :
    (X:Tri)^(n+2) ∣ G21N.crossPart -
      var3 0*X^2*(kk₁*gp (G21F.trunc n G) + kk₂*gt (G21F.trunc n G)) ∧
    (X:Tri)^(n+3) ∣ G21N.derivativePart -
      G21N.baseTerm (var3 2)*derivative G21.T (G21F.trunc n G) ∧
    (X:Tri)^(n+4) ∣ qq G - qq (G21F.trunc n G) := by
  let H₀ := G21F.trunc n G
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩,⟨c,hc⟩⟩ := jetDelay n
  have hh : (X:Tri)^4 ∣ gp H₀ := X_pow_dvd_iff.mpr (by
    intro k hk
    rw [show gp H₀ = G21F.trunc n (gp G) from part_trunc 0 n G,
      G21F.trunc, coeff_mk, if_pos (show k<n by omega)]
    exact G21N.P_initial.low k hk)
  have ht : (X:Tri)^4 ∣ gt H₀ := X_pow_dvd_iff.mpr (by
    intro k hk
    rw [show gt H₀ = G21F.trunc n (gt G) from gt_trunc n G,
      G21F.trunc, coeff_mk, if_pos (show k<n by omega)]
    exact G21N.T_initial.low k hk)
  refine ⟨?_,?_,?_⟩
  · refine ⟨var3 0*(kk₁*a+kk₂*b), ?_⟩
    rw [G21N.crossPart, pow_add]
    linear_combination var3 0*X^2*kk₁*ha + var3 0*X^2*kk₂*hb
  · obtain ⟨w,e,_⟩ := (G21N.base_initial 2).split
    refine ⟨w*c, ?_⟩
    rw [G21N.derivativePart, ← mul_sub,hc,e,show n+3=4+(n-1) by omega,pow_add]
    ring
  · let h (a b c d : Tri) (u : (X:Tri)^n ∣ a-b) (v : (X:Tri)^n ∣ c-d)
        (i : (X:Tri)^4 ∣ b) (j : (X:Tri)^4 ∣ c) : (X:Tri)^(n+4) ∣ a*c-b*d := by
      rw [show a*c-b*d=(a-b)*c+(c-d)*b by ring,pow_add]
      exact dvd_add (mul_dvd_mul u j) (mul_dvd_mul v i)
    have ep := X_pow_dvd_iff.mpr G21N.P_initial.low
    have et := X_pow_dvd_iff.mpr G21N.T_initial.low
    have p₁ := (jetDelay n).1
    have t₁ := (jetDelay n).2.1
    rw [qq,qq,pow_two,pow_two,pow_two,pow_two,
      add_sub_add_comm,add_sub_add_comm]
    rw [mul_assoc (var3 1 * var3 2 + 4 * var3 0) (gp G),
        mul_assoc (var3 1 * var3 2 + 4 * var3 0) (gp (G21F.trunc n G)),
        ← mul_sub, ← mul_sub, ← mul_sub]
    apply dvd_add
    · apply dvd_add
      · exact dvd_mul_of_dvd_right (h _ _ _ _ p₁ p₁ hh ep) _
      · exact dvd_mul_of_dvd_right (h _ _ _ _ p₁ t₁ hh et) _
    · exact dvd_mul_of_dvd_right (h _ _ _ _ t₁ t₁ ht et) _

theorem delayedRatio (n q : ℕ) (hn : 5 ≤ n) :
    (X:Tri)^(n+3) ∣ term G q - nn G*invOfUnit cc 1*rr (G21F.trunc n G)^q := by
  have d : (X:Tri)^(n-1) ∣ rr G - rr (G21F.trunc n G) := by
    rw [rr,rr,← sub_mul,← mul_sub]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (jetDelay n).2.2 _) _
  have e : (X:Tri)^4 ∣ nn G*invOfUnit cc 1 :=
    dvd_mul_of_dvd_left (X_pow_dvd_iff.mpr G21N.numerator_initial.low) _
  rw [term, ← mul_sub, show n+3=4+(n-1) by omega,pow_add]
  exact mul_dvd_mul e (dvd_trans d (sub_dvd_pow_sub_pow _ _ _))

end
end SimpleTwoSided.Seat
