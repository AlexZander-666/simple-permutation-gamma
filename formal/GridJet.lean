import InverseJet
import PosOps

namespace SimpleTwoSided.Grid
noncomputable section
open MvPolynomial

/-- Pair of homogeneous components of the two first-order operators. -/
def Split (k : ℕ) (f : Q) : Prop :=
  ∃ a b : Q, Pos (k-2) a ∧ Pos (k-1) b ∧ (k<2 → a=0) ∧ (k<1 → b=0) ∧
    (k:Q)*f+(1-u)*du f = v*(1+u)*a+(1+v)*b ∧
    (k:Q)*f+(1-v)*dv f = u*(1+v)*a+(1+u)*b

variable {k l d : ℕ} {f g a b : Q}

theorem component_mul (ha : Pos (k-d) a) (ha0 : k<d → a=0)
    (hg : Pos l g) : Pos (k+l-d) (a*g) := by
  by_cases h : k < d
  · rw [ha0 h, zero_mul]
    exact Pos.zero _
  rw [show k+l-d = (k-d)+l by omega]
  exact ha.mul hg

theorem Split.add (hf : Split k f) (hg : Split k g) : Split k (f+g) := by
  obtain ⟨a,b,ha,hb,ha0,hb0,hu,hv⟩ := hf
  obtain ⟨c,e,hc,he,hc0,he0,hu',hv'⟩ := hg
  refine ⟨a+c,b+e,ha.add hc,hb.add he,fun h => by rw [ha0 h, hc0 h, add_zero],
    fun h => by rw [hb0 h, he0 h, add_zero], ?_, ?_⟩
  · have hadd : du (f+g) = du f + du g := map_add _ _ _
    rw [hadd, mul_add, mul_add, add_add_add_comm, hu, hu']
    ring
  · have hadd : dv (f+g) = dv f + dv g := map_add _ _ _
    rw [hadd, mul_add, mul_add, add_add_add_comm, hv, hv']
    ring

theorem Split.mul (sf : Split k f) (sg : Split l g) (hf : Pos k f) (hg : Pos l g) :
    Split (k+l) (f*g) := by
  obtain ⟨a,b,ha,hb,ha0,hb0,hu,hv⟩ := sf
  obtain ⟨c,e,hc,he,hc0,he0,hu',hv'⟩ := sg
  refine ⟨a*g+c*f,b*g+e*f,(component_mul ha ha0 hg).add ?_,(component_mul hb hb0 hg).add ?_,
    fun h => by rw [ha0 (by omega), hc0 (by omega), zero_mul, zero_mul, add_zero],
    fun h => by rw [hb0 (by omega), he0 (by omega), zero_mul, zero_mul, add_zero], ?_, ?_⟩
  · rw [Nat.add_comm k l]
    exact component_mul hc hc0 hf
  · rw [Nat.add_comm k l]
    exact component_mul he he0 hf
  · calc
      _ = ((k:Q)*f+(1-u)*du f)*g + ((l:Q)*g+(1-u)*du g)*f := by
        rw [Nat.cast_add, du, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        unfold du
        ring
      _ = _ := by rw [hu, hu']; ring
  · calc
      _ = ((k:Q)*f+(1-v)*dv f)*g + ((l:Q)*g+(1-v)*dv g)*f := by
        rw [Nat.cast_add, dv, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
        unfold dv
        ring
      _ = _ := by rw [hv, hv']; ring

theorem split_const (r : ℚ) : Split 0 (C r) := by
  refine ⟨0,0,Pos.zero _,Pos.zero _,fun _ => rfl,fun _ => rfl,?_,?_⟩ <;>
    simp [du,dv]

theorem Split.pow (sf : Split k f) (hf : Pos k f) (n : ℕ) : Split (k*n) (f^n) := by
  induction n with
  | zero => simpa using split_const 1
  | succ n ih =>
    rw [Nat.mul_succ, pow_succ]
    exact ih.mul sf (hf.pow n) hf

theorem split_p : Split 2 p := by
  refine ⟨1,0,Pos.one,Pos.zero _,by omega,by omega,?_,?_⟩ <;>
    simp [p,u,v,du,dv,Derivation.leibniz] <;> ring

theorem split_y : Split 1 y := by
  refine ⟨0,1,Pos.zero _,Pos.one,fun _ => rfl,by omega,?_,?_⟩ <;>
    simp [y,u,v,du,dv] <;> ring

theorem split_z : Split 1 z := by
  refine ⟨0,1,Pos.zero _,Pos.one,fun _ => rfl,by omega,?_,?_⟩ <;>
    simp [z,p,u,v,du,dv,Derivation.leibniz] <;> ring

theorem split_term (k : ℕ) (f : Q) (hf : Pos k f) :
    ∃ a b : Q, Pos (k-2) a ∧ Pos (k-1) b ∧ (k<2 → a=0) ∧ (k<1 → b=0) ∧
    (k:Q)*f+(1-u)*du f = v*(1+u)*a+(1+v)*b ∧
    (k:Q)*f+(1-v)*dv f = u*(1+v)*a+(1+u)*b := by
  change Split k f
  induction hf with
  | zero k =>
    refine ⟨0,0,Pos.zero _,Pos.zero _,fun _ => rfl,fun _ => rfl,?_,?_⟩ <;> simp [du,dv]
  | add _ _ h1 h2 => exact h1.add h2
  | term i j l r hr =>
    have hp := Pos.p_pos.pow i
    have hy := Pos.y_pos.pow j
    have hz := Pos.z_pos.pow l
    have hpy := (split_p.pow Pos.p_pos i).mul (split_y.pow Pos.y_pos j) hp hy
    have hpyz := hpy.mul (split_z.pow Pos.z_pos l) (hp.mul hy) hz
    have hc : Pos 0 (C r) := by simpa using Pos.term 0 0 0 r hr
    simpa using (split_const r).mul hpyz hc ((hp.mul hy).mul hz)

#print axioms split_term
end
end SimpleTwoSided.Grid
