import BlockProj
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Finset.Max
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Function Finset
variable {n k l : ℕ} {σ : Perm n} {τ : Perm k} {ρ : Perm l}

/-- The set of ranks touched by one fiber of another projection. -/
def touch (f : Fin n → Fin k) (h : Fin n → Fin l) (i : Fin l) : Finset (Fin k) :=
  univ.filter fun j => ∃ x, h x = i ∧ f x = j

@[simp] theorem mem_touch {f : Fin n → Fin k} {h : Fin n → Fin l}
    {i : Fin l} {j : Fin k} : j ∈ touch f h i ↔ ∃ x, h x = i ∧ f x = j := by
  simp [touch]

theorem touch_interval {f : Fin n → Fin k} {h : Fin n → Fin l}
    (sf : Surjective f) (mf : Monotone f) (mh : Monotone h) (i : Fin l) :
    Set.OrdConnected ((touch f h i : Finset (Fin k)) : Set (Fin k)) := by
  constructor
  intro a ha b hb c hc
  change a ∈ touch f h i at ha
  change b ∈ touch f h i at hb
  change c ∈ touch f h i
  obtain ⟨x,hx,rfl⟩ := mem_touch.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_touch.mp hb
  obtain ⟨z,rfl⟩ := sf c
  rcases eq_or_lt_of_le hc.1 with e | e
  · exact mem_touch.mpr ⟨x,hx,e⟩
  rcases eq_or_lt_of_le hc.2 with d | d
  · exact mem_touch.mpr ⟨y,hy,d.symm⟩
  exact mem_touch.mpr ⟨z, le_antisymm ((mh (mf.reflect_lt d).le).trans_eq hy)
    (hx.symm.trans_le (mh (mf.reflect_lt e).le)), rfl⟩

theorem interval_form (s : Finset (Fin k)) (ne : s.Nonempty)
    (hs : Set.OrdConnected (s : Set (Fin k))) :
    ∃ a : ℕ, a + s.card ≤ k ∧ ∀ i : Fin k, i ∈ s ↔ inside a s.card i := by
  let a := s.min' ne
  let b := s.max' ne
  have ha : a ∈ s := min'_mem _ _
  have hb : b ∈ s := max'_mem _ _
  have hab : a ≤ b := min'_le _ _ hb
  have eq : s = Icc a b := by
    ext i
    exact ⟨fun h => mem_Icc.mpr ⟨min'_le _ _ h, le_max' _ _ h⟩,
      fun h => hs.out ha hb (mem_Icc.mp h)⟩
  have cc : s.card = b.val+1-a.val := by rw [eq, Fin.card_Icc]
  refine ⟨a.val, by omega, fun i => ?_⟩
  rw [eq, mem_Icc, Fin.card_Icc]
  unfold inside
  omega

theorem simple_touched (hτ : simple τ) (s t : Finset (Fin k))
    (hs : Set.OrdConnected (s : Set (Fin k))) (ht : Set.OrdConnected (t : Set (Fin k)))
    (h : ∀ j, j ∈ s ↔ τ j ∈ t) (hc : 2 ≤ s.card) : s = univ := by
  have cc : s.card = t.card := by
    apply card_bij (fun i _ => τ i) (fun i hi => (h i).mp hi)
      (fun _ _ _ _ e => τ.injective e)
    intro j hj
    obtain ⟨i,rfl⟩ := τ.surjective j
    exact ⟨i,(h i).mpr hj,rfl⟩
  by_contra bad
  have hl : s.card < k := by
    simpa using card_lt_card (ssubset_univ_iff.mpr bad)
  obtain ⟨a,ha,ea⟩ := interval_form s (card_pos.mp (by omega)) hs
  obtain ⟨b,hb,eb⟩ := interval_form t (card_pos.mp (by omega)) ht
  rw [← cc] at hb eb
  exact hτ a b _ hc hl ha hb (fun j => (ea j).symm.trans ((h j).trans (eb (τ j))))

def extreme (i : Fin n) : Prop := i.val = 0 ∨ i.val + 1 = n

theorem remove_extreme (i : Fin k) (hi : extreme i) :
    ∃ a, a + (k-1) ≤ k ∧ ∀ j : Fin k, inside a (k-1) j ↔ j ≠ i := by
  rcases hi with h | h
  · refine ⟨1, by omega, fun j => ?_⟩
    unfold inside
    omega
  · refine ⟨0, by omega, fun j => ?_⟩
    unfold inside
    omega

theorem no_corners (hτ : simple τ) (hk : 3 ≤ k) (i : Fin k) (hi : extreme i) :
    ¬ extreme (τ i) := by
  intro h
  obtain ⟨a,ha,ea⟩ := remove_extreme i hi
  obtain ⟨b,hb,eb⟩ := remove_extreme (τ i) h
  apply hτ a b (k-1) (by omega) (by omega) ha hb
  intro j
  exact (ea j).trans ((not_congr τ.injective.eq_iff.symm).trans (eb (τ j)).symm)

theorem simple_ne_three (hτ : simple τ) (hk : 3 ≤ k) : 4 ≤ k := by
  by_contra h
  let i : Fin k := ⟨0, by omega⟩
  let j : Fin k := ⟨2, by omega⟩
  have a := no_corners hτ hk i (Or.inl rfl)
  have b := no_corners hτ hk j (Or.inr (by simp only [j]; omega))
  unfold extreme at a b
  have ij : i ≠ j := by simp [i,j]
  have d := τ.injective.ne ij
  omega

theorem touch_extreme {f : Fin n → Fin k} {h : Fin n → Fin l} {i : Fin l}
    (mf : Monotone f) (mh : Monotone h)
    (full : touch f h i = univ) (x : Fin n) (hx : h x ≠ i) :
    extreme (f x) := by
  have ex (j : Fin k) := mem_touch.mp (show j ∈ touch f h i by rw [full]; exact mem_univ j)
  rcases lt_or_gt_of_ne hx with lo | hi
  · obtain ⟨y,hy,ey⟩ := ex ⟨0,by have := (f x).isLt; omega⟩
    have := mf (mh.reflect_lt (lo.trans_eq hy.symm)).le
    left
    have he : (f y).val = 0 := congrArg Fin.val ey
    omega
  · obtain ⟨y,hy,ey⟩ := ex ⟨k-1,by have := (f x).isLt; omega⟩
    have := mf (mh.reflect_lt (hy.trans_lt hi)).le
    right
    have he : (f y).val = k-1 := congrArg Fin.val ey
    omega

theorem Proj.touch_iff (a : Proj σ τ) (b : Proj σ ρ) (i : Fin l) (j : Fin k) :
    j ∈ touch a.f b.f i ↔ τ j ∈ touch a.g b.g (ρ i) := by
  rw [mem_touch, mem_touch]
  constructor
  · rintro ⟨x,rfl,rfl⟩
    exact ⟨σ x, b.comm x, a.comm x⟩
  · rintro ⟨y,hy,hy'⟩
    obtain ⟨x,rfl⟩ := σ.surjective y
    rw [b.comm] at hy
    rw [a.comm] at hy'
    exact ⟨x,ρ.injective hy,τ.injective hy'⟩

theorem Proj.fiber_le (a : Proj σ τ) (b : Proj σ ρ) (hτ : simple τ) (hk : 3 ≤ k)
    (hl : 2 ≤ l) (x y : Fin n) (h : b.f x = b.f y) : a.f x = a.f y := by
  by_contra ne
  have hx : a.f x ∈ touch a.f b.f (b.f x) := mem_touch.mpr ⟨x,rfl,rfl⟩
  have hy : a.f y ∈ touch a.f b.f (b.f x) := mem_touch.mpr ⟨y,h.symm,rfl⟩
  have hc : 2 ≤ (touch a.f b.f (b.f x)).card :=
    one_lt_card.mpr ⟨_,hx,_,hy,ne⟩
  have full := simple_touched hτ _ _ (touch_interval a.sf a.mf b.mf _)
    (touch_interval a.sg a.mg b.mg _) (a.touch_iff b (b.f x)) hc
  have other : touch a.g b.g (ρ (b.f x)) = univ := by
    ext j
    obtain ⟨t,rfl⟩ := τ.surjective j
    rw [← a.touch_iff b,full]
    simp
  obtain ⟨z,hz⟩ : ∃ z, b.f z ≠ b.f x := by
    obtain ⟨z0,h0⟩ := b.sf ⟨0,by omega⟩
    obtain ⟨z1,h1⟩ := b.sf ⟨1,by omega⟩
    by_cases he : b.f z0 = b.f x
    · exact ⟨z1, by rw [← he,h0,h1]; simp⟩
    exact ⟨z0,he⟩
  apply no_corners hτ hk _ (touch_extreme a.mf b.mf full z hz)
  rw [← a.comm]
  exact touch_extreme a.mg b.mg other _ (by rw [b.comm]; exact ρ.injective.ne hz)

theorem Proj.unique (a : Proj σ τ) (b : Proj σ ρ)
    (rel : ∀ x y, a.f x = a.f y ↔ b.f x = b.f y) :
    k = l ∧ ∀ x, (a.f x).val = (b.f x).val := rank_eq _ _ a.sf b.sf a.mf b.mf rel

theorem Proj.unique_perm {ρ : Perm k} (a : Proj σ τ) (b : Proj σ ρ)
    (ef : a.f = b.f) : τ = ρ := by
  have rel (x y) : a.g x = a.g y ↔ b.g x = b.g y := by
    obtain ⟨i,rfl⟩ := σ.surjective x
    obtain ⟨j,rfl⟩ := σ.surjective y
    rw [a.comm,a.comm,b.comm,b.comm,ef,τ.injective.eq_iff,ρ.injective.eq_iff]
  have eq := (rank_eq _ _ a.sg b.sg a.mg b.mg rel).2
  ext i
  obtain ⟨x,rfl⟩ := a.sf i
  rw [← a.comm,ef,← b.comm]
  exact eq (σ x)
end
end SimpleTwoSided.Blocks
