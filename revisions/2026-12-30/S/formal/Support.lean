import Orbit

namespace SimpleTwoSided.G21
noncomputable section
open Bridge

def Allowed (n d e : ℕ) : Prop :=
  n+2 ≤ (d+1)*(e+1) ∧ n ≤ (d+1)*(n-e)

/-- First split j into a and c, then transport by b. -/
theorem gain (i a c b : ℕ) :
    (i+1)*(i+(a+c)+1) ≤ (i+a+b+1)*(i+c+b+1) :=
  calc
    _ ≤ (i+1)*(i+(a+c)+1) + (a*c + b*(2*i+(a+c)+2+b)) := Nat.le_add_right _ _
    _ = _ := by ring

theorem transport {n i j l a b : ℕ} (hn : 2*i+j+l+1=n) (ha : a ≤ j) (hb : b ≤ l)
    (h : Allowed n i (i+j)) : Allowed n (i+a+b) (i+(j-a)+b) :=
  have eq1 : a+(j-a)=j := by omega
  have eq2 : b+(l-b)=l := by omega
  have eq3 : n-(i+j)=i+l+1 := by omega
  have eq4 : n-(i+(j-a)+b)=i+(l-b)+a+1 := by omega
  ⟨h.1.trans (by simpa only [eq1] using gain i a (j-a) b),
   h.2.trans (by simpa only [eq2, eq3, eq4, Nat.add_right_comm i b a] using gain i b (l-b) a)⟩

theorem enum_allowed {n d e : ℕ} (hn : 4 ≤ n) (h : cell d e (enumQ n) ≠ 0) :
    Allowed n d e :=
  let ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (show (∑ π : Perm n, hit d e π) ≠ 0 from (cell_enum n d e) ▸ h)
  have hs : simple π ∧ d=desc π ∧ e=desc π.symm :=
    by simpa [hit] using hπ
  by simpa only [Allowed, hs.2.1, hs.2.2] using RunWord.support π hn hs.1

theorem basis_allowed {n i j l d e : ℕ} (hn : 2*i+j+l+1=n) (hp : Allowed n i (i+j))
    (h : cell d e (p^i*y^j*z^l) ≠ 0) : Allowed n d e :=
  have ne : (∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (l+1),
     cell d e (piece i j l a b)) ≠ 0 := by simpa only [basis_pieces, cell_sum] using h
  let ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  let ⟨b, hb, hb'⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha'
  have pos : d=i+a+b ∧ e=i+(j-a)+b :=
    Classical.byContradiction fun h' => hb' (by simp [piece_cell, h'])
  have ht := transport hn (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
    (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) hp
  by simpa only [pos.1, pos.2] using ht

theorem entry_allowed {k i j a b : ℕ} {f : ℕ → ℕ → ℚ}
    (ha : a ≠ i) (he : entryQ k i j f a b ≠ 0)
    (ih : ∀ r, r < i → ∀ c, 2*r+c ≤ k → f r c ≠ 0 → Allowed (k+1) r (r+c)) :
    Allowed (k+1) i (i+j) :=
  have hab : 2*a+b ≤ k :=
    Classical.byContradiction fun h => he (by simp [entryQ,h])
  have hf : f a b ≠ 0 := fun h => he (by simp [entryQ,h])
  have hv : Basis.probe i j (basis (k+1) a b) ≠ 0 :=
    fun h => he (by simp [entryQ,h])
  have hlt : a < i := (Nat.lt_or_gt_of_ne ha).resolve_right
    (fun hi => hv (Basis.above _ _ _ _ _ hi))
  have hc : cell i (i+j) (p^a*y^b*z^(k-2*a-b)) ≠ 0 :=
    have eq := probeQ_lift i j (basis (k+1) a b)
    have hz : probeQ i j (liftP (basis (k+1) a b)) ≠ 0 :=
      eq.trans_ne (Nat.cast_ne_zero.mpr hv)
    by simpa only [cell, lift_basis, probeQ, Nat.add_sub_cancel] using hz
  basis_allowed (by omega) (ih a hlt b hab hf) hc

/-- If a nonzero pivot was not present in the input, some earlier
    row contributed there. Neither alternative uses a sign assumption. -/
theorem allowed_induction {k : ℕ} {f : ℕ → ℕ → ℚ}
    (h : ∀ i j, 2*i+j ≤ k →
      probeQ i j (ratExpansion k f) ≠ 0 → Allowed (k+1) i (i+j)) :
    ∀ i j, 2*i+j ≤ k → f i j ≠ 0 → Allowed (k+1) i (i+j) :=
  fun i => Nat.strongRecOn (motive := fun r =>
    ∀ c, 2*r+c ≤ k → f r c ≠ 0 → Allowed (k+1) r (r+c)) i fun r ih c hc hf =>
    if hp : probeQ r c (ratExpansion k f) = 0 then
      have ht : lower k r c f ≠ 0 :=
        fun hz => hf (by simpa only [hz, add_zero] using (row hc f).symm.trans hp)
      let ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
      let ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      entry_allowed (Finset.mem_erase.mp ha).1 hb ih
    else h r c hc hp

theorem signed_support {k : ℕ} {f : ℕ → ℕ → ℚ} (hn : 4 ≤ k+1)
    (h : enumQ (k+1) = ratExpansion k f) (i j : ℕ) (hv : 2*i+j ≤ k) (hf : f i j ≠ 0) :
    1 ≤ i ∧ k+1+2 ≤ (i+1)*(i+j+1) ∧ k+1 ≤ (i+1)*(i+(k-2*i-j)+1) :=
  have raw (a b : ℕ) (_ : 2*a+b ≤ k) (he : probeQ a b (ratExpansion k f) ≠ 0) :
      Allowed (k+1) a (a+b) :=
    enum_allowed hn (show cell a (a+b) (enumQ (k+1)) ≠ 0 from
      (congrArg (probeQ a b) h).trans_ne he)
  have ha := allowed_induction raw i j hv hf
  have hi : 1 ≤ i :=
    by_contra fun h' =>
      have hz : i = 0 := by omega
      have hb : k+1+2 ≤ j+1 := by simpa [hz] using ha.1
      by omega
  have hl : k+1-(i+j)=i+(k-2*i-j)+1 := by omega
  ⟨hi, ha.1, by simpa only [hl] using ha.2⟩

theorem int_support {n : ℕ} {f : ℕ → ℕ → ℤ} (hn : 4 ≤ n)
    (he : enumQ n = ratExpansion (n-1) (castZ f)) (i j : ℕ) (hv : 2*i+j ≤ n-1)
    (hf : f i j ≠ 0) :
    1 ≤ i ∧ n+2 ≤ (i+1)*(i+j+1) ∧ n ≤ (i+1)*(i+(n-1-2*i-j)+1) :=
  have en : n-1+1 = n := by omega
  have ee : enumQ (n-1+1) = ratExpansion (n-1) (castZ f) := (congrArg enumQ en).trans he
  have hh := signed_support (k := n-1) (f := castZ f) (by omega) ee i j hv
    (show (f i j : ℚ) ≠ 0 from Int.cast_ne_zero.mpr hf)
  by simpa only [en] using hh

theorem gammaZ_support {n : ℕ} (hn : 4 ≤ n) (i j : ℕ) (hv : 2*i+j ≤ n-1)
    (hf : gammaZ n i j ≠ 0) :
    1 ≤ i ∧ n+2 ≤ (i+1)*(i+j+1) ∧ n ≤ (i+1)*(i+(n-1-2*i-j)+1) :=
  int_support (f := gammaZ n) hn (enum_signed n) i j hv hf

#print axioms basis_allowed
#print axioms allowed_induction
#print axioms signed_support
#print axioms gammaZ_support
end
end SimpleTwoSided.G21
