import Basis
import RunWord

/- Recover an actual permutation from every occupied pivot of a natural expansion. -/
namespace SimpleTwoSided.Bridge
noncomputable section
open scoped Classical
open Basis Polynomial

theorem probe_monomial (i j d e : ℕ) :
    probe i j (s^d*t^e) = if d=i ∧ e=i+j then 1 else 0 := by
  rw [probe, map_mul, map_pow, map_pow, ev_s, ev_t, ← Polynomial.C_pow,
    coeff_X_pow_mul']
  split
  · rename_i h
    rw [coeff_C]
    split
    · rename_i eq
      have hd : d = i := by omega
      simp [hd, coeff_X_pow, eq_comm]
    · rename_i ne
      have hd : d ≠ i := by omega
      simp [hd]
  · rename_i h
    have hd : d ≠ i := by omega
    simp [hd]

theorem witness {n i j : ℕ} {g : ℕ → ℕ → ℕ} (hn : 1 ≤ n)
    (he : enumerator n = expansion n g) (hij : 2*i+j ≤ n-1) (hg : g i j ≠ 0) :
    ∃ π : Equiv.Perm (Fin n), simple π ∧ desc π = i ∧ desc π.symm = i+j := by
  have h : probe i j (enumerator n) ≠ 0 := by
    rw [he, probe_expansion, ← Finset.add_sum_erase _ _
      (Finset.mem_range.mpr (show i < n by omega)), probe_row _ _ _ _ hn hij]
    omega
  rw [enumerator, probe_sum] at h
  obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hs : simple π
  · refine ⟨π,hs,?_⟩
    simpa only [if_pos hs, probe_monomial, ne_eq, ite_eq_right_iff,
      one_ne_zero, imp_false, not_not] using hπ
  · simp [hs, probe] at hπ

theorem support_nat {n i j : ℕ} {g : ℕ → ℕ → ℕ} (hn : 4 ≤ n)
    (he : enumerator n = expansion n g) (hij : 2*i+j ≤ n-1) (hg : g i j ≠ 0) :
    1 ≤ i ∧ n+2 ≤ (i+1)*(i+j+1) ∧ n ≤ (i+1)*(i+(n-1-2*i-j)+1) := by
  obtain ⟨π,hπ,hd,he'⟩ := witness (by omega) he hij hg
  have b := RunWord.support π hn hπ
  rw [hd, he', show n - (i+j) = i+(n-1-2*i-j)+1 by omega] at b
  refine ⟨?_,b⟩
  by_contra! h
  have hi : i = 0 := by omega
  simp [hi] at b
  omega

end
end SimpleTwoSided.Bridge
