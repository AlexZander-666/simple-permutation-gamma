import Examples

namespace SimpleTwoSided.Examples
noncomputable section

/-- Sparse tables with no iteration over the triangle. -/
def point (i j r a b : ℕ) : ℕ := if a=i then if b=j then r else 0 else 0

theorem pointExpansion {n : ℕ} (i j r : ℕ) (h : 2*i+j < n) :
    expansion n (point i j r) = (r:P) * basis n i j := by
  rw [expansion, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (by omega)),
    Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega))]
  · simp [point, show 2*i+j ≤ n-1 by omega]
  all_goals intro b _ hb
  all_goals simp [point, hb]

theorem addExpansion (n : ℕ) (g h : ℕ → ℕ → ℕ) :
    expansion n (g+h) = expansion n g + expansion n h := by
  simp only [expansion, Pi.add_apply, Nat.cast_add, add_mul, ite_add_zero,
    Finset.sum_add_distrib]

def gamma4 := point 1 1 1
def gamma5 := point 2 0 6
def gamma6 := point 1 2 1 + point 2 0 5 + point 2 1 14

theorem expansion4 : enumerator 4 = expansion 4 gamma4 := by
  rw [gamma4, pointExpansion 1 1 1 (by decide), enumerator_four]
  norm_num [basis]

theorem expansion5 : enumerator 5 = expansion 5 gamma5 := by
  rw [gamma5, pointExpansion 2 0 6 (by decide), enumerator_five]
  norm_num [basis]

theorem expansion6 : enumerator 6 = expansion 6 gamma6 := by
  rw [gamma6, addExpansion, addExpansion, pointExpansion 1 2 1 (by decide),
    pointExpansion 2 0 5 (by decide), pointExpansion 2 1 14 (by decide), enumerator_six]
  norm_num [basis, mul_assoc]

theorem coordinates4 (g : ℕ → ℕ → ℕ) (h : enumerator 4 = expansion 4 g) :
    ∀ i j, 2*i+j ≤ 3 → g i j = gamma4 i j :=
  Basis.unique (n := 4) (by decide) g gamma4 (h.symm.trans expansion4)

theorem coordinates5 (g : ℕ → ℕ → ℕ) (h : enumerator 5 = expansion 5 g) :
    ∀ i j, 2*i+j ≤ 4 → g i j = gamma5 i j :=
  Basis.unique (n := 5) (by decide) g gamma5 (h.symm.trans expansion5)

theorem coordinates6 (g : ℕ → ℕ → ℕ) (h : enumerator 6 = expansion 6 g) :
    ∀ i j, 2*i+j ≤ 5 → g i j = gamma6 i j :=
  Basis.unique (n := 6) (by decide) g gamma6 (h.symm.trans expansion6)

#print axioms pointExpansion
#print axioms addExpansion
#print axioms expansion4
#print axioms expansion5
#print axioms expansion6
#print axioms coordinates4
#print axioms coordinates5
#print axioms coordinates6
end
end SimpleTwoSided.Examples
