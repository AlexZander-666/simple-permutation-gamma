import Agreement
import Eliminate
import GridJet
import BlockFinal
import BridgeAll

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

@[simp] theorem coeff_S (n : ℕ) : coeff n S = small n := coeff_mk n small

theorem split_exists (n : ℕ) :
    ∃ w : Q × Q, Gr ((n:ℤ)+(-3)) w.1 ∧ Gr ((n:ℤ)+(-2)) w.2 ∧
    (Pos (n-1) (small n) →
      coeff n (L 0 u S) = v*(1+u)*w.1 + (1+v)*w.2 ∧
      coeff n (L 1 v S) = u*(1+v)*w.1 + (1+u)*w.2) := by
  by_cases hn : 4 ≤ n
  · by_cases hp : Pos (n-1) (small n)
    · obtain ⟨a,b,ha,hb,_,_,hu,hv⟩ := Grid.split_term _ _ hp
      have h : ((↑(n-1:ℕ)):Q) = (n:Q)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
      refine ⟨(a,b), ?_, ?_,fun _ => ?_⟩
      · have he : (n:ℤ)+(-3) = ((n-1-2:ℕ):ℤ) := by omega
        rw [he]; exact Gr.ofPos ha
      · have he : (n:ℤ)+(-2) = ((n-1-1:ℕ):ℤ) := by omega
        rw [he]; exact Gr.ofPos hb
      · rw [coeff_L, coeff_L, coeff_S, ← h]
        exact ⟨hu,hv⟩
    · exact ⟨(0,0),Gr.zero _,Gr.zero _,fun h => (hp h).elim⟩
  · exact ⟨(0,0),Gr.zero _,Gr.zero _,by simp [coeff_L,small,hn]⟩

def jp : PS := mk fun n => (split_exists n).choose.1
def jt : PS := mk fun n => (split_exists n).choose.2
theorem gp_jp : GP (-3) jp := fun n => by
  rw [jp, coeff_mk]; exact (split_exists n).choose_spec.1
theorem gp_jt : GP (-2) jt := fun n => by
  rw [jt, coeff_mk]; exact (split_exists n).choose_spec.2.1

def lu : PS := C v*(1+C u)*jp+(1+C v)*jt
def lv : PS := C u*(1+C v)*jp+(1+C u)*jt

theorem component_match {n : ℕ} (hs : ∀ m < n, Pos (m-1) (small m)) :
    Agree n (L 0 u S) lu ∧ Agree n (L 1 v S) lv := by
  have aux (k : ℕ) (hk : k<n) :
      coeff k (L 0 u S) = coeff k lu ∧ coeff k (L 1 v S) = coeff k lv := by
    have h := (split_exists k).choose_spec.2.2 (hs k hk)
    rw [lu, lv, map_add, map_add, ← map_one (C (R:=Q)), ← map_add C, ← map_add C,
      ← map_mul C, ← map_mul C, coeff_C_mul, coeff_C_mul, coeff_C_mul, coeff_C_mul,
      jp, jt, coeff_mk, coeff_mk]
    exact h
  exact ⟨fun k hk => (aux k hk).1, fun k hk => (aux k hk).2⟩

theorem starts_S : Starts 4 S := by
  intro k hk
  rw [coeff_S, small, if_neg (Nat.not_le_of_gt hk)]

theorem starts_Z : Starts 4 Z := by
  apply starts_S.sub
  rintro (_|k) hk
  · simp
  rw [coeff_B,starts_S k (by omega)]
  simp [linear, moment, du, dv]

theorem starts_L (i : Fin 2) (q : Q) : Starts 1 (L i q S) := by
  intro k hk
  rw [coeff_L,starts_S k (by omega)]
  simp

theorem starts_lu : Starts 1 lu := by
  have hp : constantCoeff jp = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (gp_jp 0).2 (by decide)
  have ht : constantCoeff jt = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact (gp_jt 0).2 (by decide)
  apply Starts.of_zero
  simp [lu, hp, ht]

theorem approx_mix {n : ℕ} (ha : Agree n (L 0 u S) lu) (hb : Agree n (L 1 v S) lv) :
    Agree (n+1) (C p*X^2*mix (L 0 u S) (L 1 v S)) (C p*X^2*mix lu lv) := by
  have h : Agree n (mix (L 0 u S) (L 1 v S)) (mix lu lv) :=
    ((ha.add hb).left _).add (((ha.left _).add (hb.left _)).left _)
  exact h.delayLeft (((Starts.xpow 2).left (C p)).mono (by decide : 1 ≤ 2))

theorem approx_square {n : ℕ} (ha : Agree n (L 0 u S) lu) (hb : Agree n (L 1 v S) lv) :
    Agree (n+1) (C p*A^2*(L 0 u S*L 1 v S)) (C p*A^2*(lu*lv)) :=
  (ha.step hb (starts_L 1 v) starts_lu).left _

end
end SimpleTwoSided.Formal
