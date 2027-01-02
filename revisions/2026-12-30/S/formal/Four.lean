import Examples

namespace SimpleTwoSided.Examples
noncomputable section
open scoped Classical
open RunWord

/-- The cycle (0 1 3 2), written in the paper with labels starting at 1. -/
def first : Equiv.Perm (Fin 4) :=
  ((Equiv.swap 0 1).trans (Equiv.swap 0 3)).trans (Equiv.swap 0 2)

theorem words :
    (first 0, first 1, first 2, first 3) = (1,3,0,2) ∧
    (first.symm 0, first.symm 1, first.symm 2, first.symm 3) = (2,0,3,1) :=
  ⟨rfl, rfl⟩

theorem simpleFirst : simple first := by
  intro a b k hk hk' ha hb h
  have h0 : a ≤ 0 ∧ 0 < a+k ↔ b ≤ 1 ∧ 1 < b+k := h 0
  have h1 : a ≤ 1 ∧ 1 < a+k ↔ b ≤ 3 ∧ 3 < b+k := h 1
  have h2 : a ≤ 2 ∧ 2 < a+k ↔ b ≤ 0 ∧ 0 < b+k := h 2
  have h3 : a ≤ 3 ∧ 3 < a+k ↔ b ≤ 2 ∧ 2 < b+k := h 3
  omega

theorem simpleSecond : simple first.symm :=
  fun a b k hk hk' ha hb h =>
    simpleFirst b a k hk hk' hb ha (fun i => by simpa using (h (first i)).symm)

theorem descents : desc first = 1 ∧ desc first.symm = 2 :=
  ⟨(desc_drops first).trans rfl, (desc_drops first.symm).trans rfl⟩

theorem first_ne : first ≠ first.symm :=
  fun h => absurd (descents.1.symm.trans ((congrArg desc h).trans descents.2)) (by decide)

/-- Evaluation at one counts the simple permutations, without listing them. -/
theorem countByEval (n : ℕ) :
    MvPolynomial.eval (fun _ => (1 : ℕ)) (enumerator n) =
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => simple σ)).card := by
  simp [enumerator, s, t, map_sum, apply_ite, Finset.sum_boole]

theorem count4 :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => simple σ)).card = 2 := by
  norm_num [← countByEval, enumerator_four, s, t]

theorem onlyTwo :
    Finset.univ.filter (fun σ : Equiv.Perm (Fin 4) => simple σ) = {first, first.symm} :=
  Eq.symm (Finset.eq_of_subset_of_card_le
    (Finset.insert_subset_iff.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpleFirst⟩,
        Finset.singleton_subset_iff.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, simpleSecond⟩)⟩)
    (count4.trans (Finset.card_pair first_ne).symm).le)

theorem pairContribution : enumerator 4 = s*t^2 + s^2*t := by
  rw [enumerator, ← Finset.sum_filter, onlyTwo, Finset.sum_pair first_ne,
    Equiv.symm_symm, descents.1, descents.2, pow_one, pow_one]

#print axioms words
#print axioms simpleFirst
#print axioms simpleSecond
#print axioms descents
#print axioms first_ne
#print axioms countByEval
#print axioms count4
#print axioms onlyTwo
#print axioms pairContribution
end
end SimpleTwoSided.Examples
