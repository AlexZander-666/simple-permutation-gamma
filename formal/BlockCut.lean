import BlockLayout
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Finset Function
variable {n k : ℕ} {σ : Perm n} {τ ρ : Perm 2} {d : Fin 2 → ℕ} {r : Patterns d}

structure Cut (σ : Perm n) (τ : Perm 2) (A : Finset (Fin n)) : Prop where
  left : A.Nonempty
  right : ∃ x, x ∉ A
  cross : ∀ {x y}, x ∈ A → y ∉ A → x < y ∧ (σ x < σ y ↔ τ 0 < τ 1)

def splitAt (σ : Perm n) (τ : Perm 2) := ∃ A, Cut σ τ A

def first (a : Proj σ τ) := univ.filter fun x => a.f x = 0

theorem bin (i : Fin 2) : i = 0 ∨ i = 1 := by omega

@[simp] theorem mem_first {a : Proj σ τ} {x} : x ∈ first a ↔ a.f x = 0 := by simp [first]

theorem Proj.cut (a : Proj σ τ) : Cut σ τ (first a) := by
  obtain ⟨x,hx⟩ := a.sf 0
  obtain ⟨y,hy⟩ := a.sf 1
  refine ⟨⟨x,mem_first.mpr hx⟩,⟨y,by simp [hy]⟩,?_⟩
  intro i j hi hj
  rw [mem_first] at hi hj
  have eq := (bin (a.f j)).resolve_left hj
  refine ⟨a.mf.reflect_lt (by rw [hi,eq]; decide),?_⟩
  have ne : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  constructor
  · intro lt
    have le := a.mg lt.le
    rw [a.comm,a.comm,hi,eq] at le
    exact lt_of_le_of_ne le ne
  · intro h
    apply a.mg.reflect_lt
    rwa [a.comm,a.comm,hi,eq]

theorem Cut.exists_proj {A} (c : Cut σ τ A) : ∃ a : Proj σ τ, first a = A := by
  let f (x : Fin n) : Fin 2 := if x ∈ A then 0 else 1
  let g (y : Fin n) := τ (f (σ.symm y))
  have eq (x : Fin n) : g (σ x) = τ (f x) := by simp [g]
  have mf : Monotone f := by
    intro x y le
    simp only [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · decide
    · exact ((c.cross hy hx).1.not_ge le).elim
    · exact le_rfl
  have mg : Monotone g := by
    intro x y le
    obtain ⟨x,rfl⟩ := σ.surjective x
    obtain ⟨y,rfl⟩ := σ.surjective y
    rw [eq,eq]
    simp only [f]
    split_ifs with hx hy hy
    · exact le_rfl
    · have ne : x ≠ y := (c.cross hx hy).1.ne
      exact ((c.cross hx hy).2.mp (lt_of_le_of_ne le (σ.injective.ne ne))).le
    · exact le_of_not_gt (fun h => ((c.cross hy hx).2.mpr h).not_ge le)
    · exact le_rfl
  have sf : Surjective f := by
    intro i
    rcases bin i with rfl | rfl
    · obtain ⟨x,hx⟩ := c.left
      exact ⟨x,if_pos hx⟩
    · obtain ⟨x,hx⟩ := c.right
      exact ⟨x,if_neg hx⟩
  have sg : Surjective g := τ.surjective.comp (sf.comp σ.symm.surjective)
  refine ⟨⟨f,g,mf,mg,sf,sg,eq⟩,?_⟩
  ext x
  rw [mem_first]
  change f x = 0 ↔ _
  simp [f]

theorem Cut.nested {A B} (a : Cut σ τ A) (b : Cut σ ρ B) : A ⊆ B ∨ B ⊆ A := by
  by_cases h : A ⊆ B
  · exact Or.inl h
  obtain ⟨x,hx,he⟩ := not_subset.mp h
  right
  intro y hy
  by_contra hn
  exact (a.cross hx hn).1.not_ge (b.cross hy he).1.le

theorem Cut.same {A B} (a : Cut σ τ A) (b : Cut σ ρ B) : τ = ρ := by
  obtain ⟨x,hx,hx'⟩ : ∃ x, x ∈ A ∧ x ∈ B := by
    rcases a.nested b with h | h
    · obtain ⟨x,hx⟩ := a.left
      exact ⟨x,hx,h hx⟩
    · obtain ⟨x,hx⟩ := b.left
      exact ⟨x,h hx,hx⟩
  obtain ⟨y,hy,hy'⟩ : ∃ y, y ∉ A ∧ y ∉ B := by
    rcases a.nested b with h | h
    · obtain ⟨y,hy⟩ := b.right
      exact ⟨y,fun e => hy (h e),hy⟩
    · obtain ⟨y,hy⟩ := a.right
      exact ⟨y,hy,fun e => hy (h e)⟩
  have he := (a.cross hx hy).2.symm.trans (b.cross hx' hy').2
  have hτ : τ 0 ≠ τ 1 := τ.injective.ne (by decide)
  have hρ : ρ 0 ≠ ρ 1 := ρ.injective.ne (by decide)
  apply Equiv.ext
  intro i
  rcases bin i with rfl | rfl <;> omega

theorem Diagram.head_iff (a : Diagram σ τ d r) (x : Fin n) :
    x ∈ first a.proj ↔ ∃ i, a.lhs.put 0 i = x := by
  rw [mem_first]
  refine ⟨fun h => a.lhs.has (i := 0) h, ?_⟩
  rintro ⟨i,rfl⟩
  exact a.proj_put _ _

theorem Diagram.head_order (a : Diagram σ τ d r) (i j : Fin (d 0)) :
    σ (a.lhs.put 0 i) < σ (a.lhs.put 0 j) ↔ r 0 i < r 0 j := by
  rw [a.eq,a.eq,(a.rhs.inc _).lt_iff_lt]

theorem Diagram.smaller (a : Diagram σ τ d r) :
    splitAt (r 0) τ ↔ ∃ B, Cut σ τ B ∧ B ⊂ first a.proj := by
  constructor
  · rintro ⟨A,c⟩
    let B := A.image (a.lhs.put 0)
    have mem (i) : a.lhs.put 0 i ∈ B ↔ i ∈ A := by simp [B,mem_image,(a.lhs.inc 0).injective.eq_iff]
    have sub : B ⊆ first a.proj := by
      intro z hz
      obtain ⟨i,_,rfl⟩ := mem_image.mp hz
      exact (a.head_iff _).mpr ⟨i,rfl⟩
    obtain ⟨x,hx⟩ := c.left
    obtain ⟨y,hy⟩ := c.right
    have miss : a.lhs.put 0 y ∉ B := fun h => hy ((mem _).mp h)
    refine ⟨B,⟨⟨_,(mem x).mpr hx⟩,⟨_,miss⟩,?_⟩,sub,fun h => miss (h ((a.head_iff _).mpr ⟨y,rfl⟩))⟩
    intro i j hi hj
    by_cases h : j ∈ first a.proj
    · obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
      obtain ⟨v,rfl⟩ := (a.head_iff _).mp h
      have hv : v ∉ A := fun t => hj ((mem _).mpr t)
      exact ⟨a.lhs.inc _ (c.cross hu hv).1,(a.head_order _ _).trans (c.cross hu hv).2⟩
    exact a.proj.cut.cross (sub hi) h
  · rintro ⟨B,b,sub,bad⟩
    let A := univ.filter fun x => a.lhs.put 0 x ∈ B
    have mem (i) : i ∈ A ↔ a.lhs.put 0 i ∈ B := by simp [A]
    obtain ⟨x,hx⟩ := b.left
    obtain ⟨u,rfl⟩ := (a.head_iff x).mp (sub hx)
    obtain ⟨y,hy,hy'⟩ := not_subset.mp bad
    obtain ⟨v,rfl⟩ := (a.head_iff y).mp hy
    refine ⟨A,⟨⟨u,(mem _).mpr hx⟩,⟨v,fun h => hy' ((mem _).mp h)⟩,?_⟩⟩
    intro i j hi hj
    have cross := b.cross ((mem i).mp hi) (fun h => hj ((mem j).mpr h))
    exact ⟨(a.lhs.inc _).lt_iff_lt.mp cross.1,(a.head_order _ _).symm.trans cross.2⟩

theorem minimal_binary (h : splitAt σ τ) :
    ∃ d, ∃ r : Patterns d, Nonempty (Diagram σ τ d r) ∧ ¬ splitAt (r 0) τ := by
  have h' : ∃ m, ∃ A, Cut σ τ A ∧ A.card = m := by
    obtain ⟨A,c⟩ := h
    exact ⟨_,A,c,rfl⟩
  obtain ⟨A,c,he⟩ := Nat.find_spec h'
  obtain ⟨p,hp⟩ := c.exists_proj
  obtain ⟨d,r,a,e⟩ := Diagram.extract p
  refine ⟨d,r,⟨a⟩,?_⟩
  intro hs
  obtain ⟨B,b,sub⟩ := a.smaller.mp hs
  have eq : first a.proj = first p := by simp [first,e]
  rw [eq,hp] at sub
  exact (card_lt_card sub).not_ge (he.trans_le (Nat.find_min' h' ⟨B,b,rfl⟩))

theorem binary_unique {d' : Fin 2 → ℕ} {r' : Patterns d'}
    (a : Diagram σ τ d r) (b : Diagram σ τ d' r')
    (ha : ¬ splitAt (r 0) τ) (hb : ¬ splitAt (r' 0) τ) : a.proj.f = b.proj.f := by
  have sub : first a.proj = first b.proj := by
    rcases a.proj.cut.nested b.proj.cut with le | le
    · exact Subset.antisymm le (by
        by_contra bad
        exact hb (b.smaller.mpr ⟨_,a.proj.cut,le,bad⟩))
    · exact Subset.antisymm (by
        by_contra bad
        exact ha (a.smaller.mpr ⟨_,b.proj.cut,le,bad⟩)) le
  funext i
  have eq : a.proj.f i = 0 ↔ b.proj.f i = 0 := by rw [← mem_first,← mem_first,sub]
  omega

theorem large_not_binary {π : Perm k} (a : Proj σ π) (hπ : simple π) (hk : 3 ≤ k) :
    ¬ splitAt σ τ := by
  rintro ⟨A,c⟩
  obtain ⟨b,_⟩ := c.exists_proj
  choose f hf using b.sf
  have sf : Surjective (a.f ∘ f) := by
    intro i
    obtain ⟨x,rfl⟩ := a.sf i
    exact ⟨b.f x,a.fiber_le b hπ hk le_rfl _ x (hf _)⟩
  have le : k ≤ 2 := by simpa using Fintype.card_le_of_surjective _ sf
  omega
end
end SimpleTwoSided.Blocks
