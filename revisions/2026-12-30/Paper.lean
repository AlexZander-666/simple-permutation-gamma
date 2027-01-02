import Seat

namespace SimpleTwoSided.Paper
noncomputable section
open Formal Formal.G21L3 G21 G21F PowerSeries

-- Nonnegativity in the independent ring. Both convolutions are finite.
def NN (f : Tri) : Prop := ∀ k, Nonneg3 (coeff k f)

theorem plus {f g : Tri} (hf : NN f) (hg : NN g) : NN (f+g) := by
  intro k m
  rw [map_add,MvPolynomial.coeff_add]
  exact add_nonneg (hf k m) (hg k m)

theorem times {f g : Tri} (hf : NN f) (hg : NN g) : NN (f*g) := by
  intro k m
  rw [coeff_mul,MvPolynomial.coeff_sum]
  apply Finset.sum_nonneg
  intro ij _
  rw [MvPolynomial.coeff_mul]
  exact Finset.sum_nonneg fun ab _ => mul_nonneg (hf ij.1 ab.1) (hg ij.2 ab.2)

theorem nnOne : NN 1 := Grade.one.lift_nonneg (by rw [map_one]; exact GP.one)

theorem nnPow {f : Tri} (h : NN f) (q : ℕ) : NN (f^q) := by
  induction q with
  | zero => rw [pow_zero]; exact nnOne
  | succ q ih => rw [pow_succ]; exact times ih h

theorem nnX : NN X := Grade.x.lift_nonneg (by rw [ex]; exact GP.x)
theorem nnP : NN (var3 0) := grade_p.lift_nonneg (by rw [ep]; exact GP.cp)
theorem nnY : NN (var3 1) := grade_y.lift_nonneg (by rw [ey]; exact GP.cy)
theorem nnZ : NN (var3 2) := grade_z.lift_nonneg (by rw [ez]; exact GP.cz)
theorem nnA : NN aa := plus (plus nnOne (times nnZ nnX)) (times nnP (nnPow nnX 2))
theorem nn4 : NN 4 := Grade.four.lift_nonneg (by rw [map_ofNat]; exact GP.four)

theorem nnInv : NN (invOfUnit cc 1) := by
  have loss : NN (1-cc) := by
    rw [cc, show ∀ a b c : Tri, 1-(1-a-b-c) = a+b+c by intros; ring]
    exact plus (plus (times (times nn4 nnP) (nnPow nnX 2))
      (times (times (times (Grade.two.lift_nonneg (by rw [map_ofNat]; exact GP.two))
        nnP) nnZ) (nnPow nnX 3))) (times (nnPow nnP 2) (nnPow nnX 4))
  intro k m
  rw [Seat.geomIndependent, MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun q _ => nnPow loss q k m

theorem nnK : NN (kk₁ * invOfUnit cc 1) ∧ NN (kk₂ * invOfUnit cc 1) := by
  rw [G21K.div₁,G21K.div₂]
  exact ⟨plus (plus (times nnY nnZ) (times nn4 nnP)) (times G21K.rem₁_nonneg nnInv),
    plus (times (Grade.two.lift_nonneg (by rw [map_ofNat]; exact GP.two)) (plus nnZ nnY))
      (times G21K.rem₂_nonneg nnInv)⟩

theorem firstFactor {n : ℕ} (hs : Earlier n) :
    NN (nn (G21F.trunc n G)*invOfUnit cc 1) := by
  let f := G21F.trunc n G
  let i := invOfUnit cc 1
  have b {v : Tri} (h : NN v) : NN (G21N.baseTerm v) :=
    times (times nnP (nnPow nnX 4))
      (plus (plus h (times (times nn4 nnP) nnX)) (times (times nnP nnZ) (nnPow nnX 2)))
  have e : nn f * i =
      (G21N.baseTerm (var3 1) + G21N.baseTerm (var3 2)*derivative G21.T f)*i +
      var3 0*X^2*((kk₁*i)*gp f+(kk₂*i)*gt f) + var3 0*aa^2*qq f*i := by
    unfold nn G21N.baseTerm
    ring
  change NN (nn f*i)
  rw [e]
  exact plus (plus (times (plus (b nnY) (times (b nnZ)
    (fun k => (truncated_positive hs k).2.2.1))) nnInv)
    (times (times nnP (nnPow nnX 2)) (plus (times nnK.1 (fun k => (truncated_positive hs k).1))
      (times nnK.2 (fun k => (truncated_positive hs k).2.1)))))
    (times (times (times nnP (nnPow nnA 2)) (fun k => (truncated_positive hs k).2.2.2)) nnInv)

theorem quot {n : ℕ} (hs : Earlier n) : NN (quot3 (G21F.trunc n G)) := by
  have h : NN (rr (G21F.trunc n G)) :=
    times (times (nnPow nnA 2) (fun k => (truncated_positive hs k).2.2.1)) nnInv
  intro k m
  rw [(fits_trunc n).geom (grade_G.cut n), MvPolynomial.coeff_sum]
  exact Finset.sum_nonneg fun q _ => times (firstFactor hs) (nnPow h q) k m

-- An arbitrary already nonnegative signed row supplies its own natural expansion.
theorem natAt (n : ℕ) (hn : 4 ≤ n) (h : RowOK n) :
    enumerator n = expansion n (fun i j => (gammaZ n i j).toNat) := by
  apply Bridge.lift_injective
  change enumQ n = _
  rw [enum_signed,Bridge.lift_expansion,Bridge.ratExpansion,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases e : 2*i+j ≤ n-1
  · have q : castZ (gammaZ n) i j = ((gammaZ n i j).toNat : ℚ) := by
      rw [castZ, ← Int.cast_natCast, Int.toNat_of_nonneg (h i j e)]
    rw [if_pos e, if_pos e, q, map_natCast, Bridge.lift_basis]
  · rw [if_neg e,if_neg e]

theorem linearSigned (n : ℕ) (h : 4 ≤ n → RowOK n) :
    Pos n (linear n (small n)) := by
  by_cases hn : 4 ≤ n
  · let g := fun i j => (gammaZ n i j).toNat
    have he : enumerator n = expansion n g := natAt n hn (h hn)
    rw [small,if_pos hn,enumQ,he,Bridge.lift_expansion,Bridge.linear_sum]
    apply Pos.sum
    intro i _
    rw [Bridge.linear_sum]
    apply Pos.sum
    intro j _
    split
    next hij =>
      by_cases hz : g i j = 0
      · rw [hz,Nat.cast_zero,zero_mul,Bridge.linear_zero]
        exact Pos.zero _
      obtain ⟨hi,hj,hl⟩ := Seat.legalSupport hn he i j hij hz
      have hb := Bridge.linear_main i j (n-1-2*i-j) n (by omega) hi (by
        simpa only [Nat.add_right_comm i j 1] using hj) (by
        simpa only [Nat.add_right_comm i (n-1-2*i-j) 1] using hl)
      rw [Bridge.linear_nat]
      simpa only [zero_add] using (Pos.nat (g i j)).mul hb
    next => rw [Bridge.linear_zero]; exact Pos.zero _
  · rw [small,if_neg hn,Bridge.linear_zero]
    exact Pos.zero _

theorem inductionRows (n : ℕ) : 4 ≤ n → RowOK n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn i j hij
    have hs : Earlier n := fun m hm => signed_to_pos (ih m hm)
    cases n with
    | zero => omega
    | succ k =>
      have l := linearSigned k (ih k (Nat.lt_succ_self k))
      obtain ⟨a,_,e⟩ := Bridge.cone l
      have hw := pack_weight k a
      have he := (eval_pack k a).trans e.symm
      have hpos : Nonneg3 (coeff (k+1) G) := by
        rw [row_identity k hw he]
        intro m
        rw [MvPolynomial.coeff_add]
        exact add_nonneg (nonneg_of_pos hw (he.symm ▸ l) m) (quot hs (k+1) m)
      have t := hpos (triple (k+1-1) i j)
      rw [gamma_row hn hij] at t
      exact_mod_cast t

theorem triangle : ∀ n : ℕ, 1 ≤ n →
    ∃! f : G21H.Index n → ℕ, enumerator n = expansion n (G21H.extend f) := by
  intro n hn
  have h : ∃ g, enumerator n = expansion n g :=
    if hp : 4 ≤ n then ⟨_, natAt n hp (inductionRows n hp)⟩
    else Bridge.small_cases n hn (Nat.lt_of_not_ge hp)
  obtain ⟨g,hg⟩ := h
  exact ⟨fun a => g a.val.1 a.val.2, hg.trans (G21H.restrict_expansion n g).symm,
    fun f hf => funext fun a =>
      (show G21H.extend f a.val.1 a.val.2 = f a from dif_pos a.property).symm.trans
        (Basis.unique hn (G21H.extend f) g (hf.symm.trans hg) a.val.1 a.val.2 a.property)⟩
end
end SimpleTwoSided.Paper
