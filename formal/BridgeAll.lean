import BridgeLinear
import BridgeFinal
import PosOps

namespace SimpleTwoSided.Bridge
noncomputable section
open Formal

theorem linear_zero (n : ℕ) : linear n 0 = 0 := by
  simp [linear,moment,du,dv]

theorem linear_sum (n : ℕ) (s : Finset ℕ) (f : ℕ → Q) :
    linear n (∑ a ∈ s, f a) = ∑ a ∈ s, linear n (f a) := by
  simp only [linear,moment,du,dv,map_sum,Finset.mul_sum,← Finset.sum_add_distrib]

theorem linear_nat (n m : ℕ) (f : Q) :
    linear n ((m:Q)*f) = (m:Q) * linear n f := by
  simp only [linear,moment,du,dv,MvPolynomial.pderiv_mul,dp_nat,zero_mul,zero_add]
  ring

theorem linear_small (n : ℕ) (h : Pos (n-1) (small n)) :
    Pos n (Formal.linear n (small n)) := by
  by_cases hn : 4 ≤ n
  · rw [small, if_pos hn] at h ⊢
    obtain ⟨g,hg⟩ := integral n (by omega) h
    rw [enumQ,hg,lift_expansion,linear_sum]
    apply Pos.sum
    intro i _
    rw [linear_sum]
    apply Pos.sum
    intro j _
    by_cases hij : 2*i+j ≤ n-1
    · rw [if_pos hij]
      by_cases hne : g i j = 0
      · rw [hne,Nat.cast_zero,zero_mul,linear_zero]
        exact Pos.zero _
      · obtain ⟨hi,hj,hl⟩ := support n g hn hg i j hij hne
        have hb := linear_main i j (n-1-2*i-j) n (by omega) hi hj hl
        rw [linear_nat]
        simpa only [zero_add] using (Pos.nat (g i j)).mul hb
    · rw [if_neg hij,linear_zero]
      exact Pos.zero _
  · rw [small,if_neg hn,linear_zero]
    exact Pos.zero _

end
end SimpleTwoSided.Bridge
