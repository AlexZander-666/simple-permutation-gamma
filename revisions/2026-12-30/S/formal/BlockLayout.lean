import BlockTouch
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.BigOperators
namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Function Finset
variable {n k : ℕ} {σ : Perm n} {τ : Perm k} {d : Fin k → ℕ}

abbrev Slots (d : Fin k → ℕ) := Σ i, Fin (d i)
abbrev Patterns (d : Fin k → ℕ) := ∀ i, Perm (d i)
abbrev one (k : ℕ) : Perm k := Equiv.refl _

/-- A layout embeds consecutive fibers in rank order. -/
structure Layout (n : ℕ) (τ : Perm k) (d : Fin k → ℕ) where
  put : ∀ i, Fin (d i) → Fin n
  inc : ∀ i, StrictMono (put i)
  sep : ∀ {i j}, τ i < τ j → ∀ x y, put i x < put j y
  cov : ∀ z, ∃ i x, put i x = z

namespace Layout

def equiv (L : Layout n τ d) : Slots d ≃ Fin n :=
  Equiv.ofBijective (fun x => L.put x.1 x.2) (by
    constructor
    · rintro ⟨i,x⟩ ⟨j,y⟩ h
      change L.put i x = L.put j y at h
      rcases lt_trichotomy (τ i) (τ j) with lt | eq | gt
      · exact ((L.sep lt x y).ne h).elim
      · obtain rfl := τ.injective eq
        obtain rfl := (L.inc i).injective h
        rfl
      · exact ((L.sep gt y x).ne h.symm).elim
    · intro z
      obtain ⟨i,x,h⟩ := L.cov z
      exact ⟨⟨i,x⟩,h⟩)

theorem size (L : Layout n τ d) : ∑ i, d i = n := by
  simpa [Slots, Fintype.card_sigma] using Fintype.card_congr L.equiv

def rank (L : Layout n τ d) (z : Fin n) := τ (L.equiv.symm z).1

@[simp] theorem rank_put (L : Layout n τ d) (i) (x) : L.rank (L.put i x) = τ i := by
  change τ (L.equiv.symm (L.equiv ⟨i,x⟩)).1 = τ i
  rw [Equiv.symm_apply_apply]

theorem ranks (L : Layout n τ d) (pos : ∀ i, 0 < d i) : Surjective L.rank := by
  intro j
  obtain ⟨i,rfl⟩ := τ.surjective j
  exact ⟨_,L.rank_put i ⟨0,pos i⟩⟩

theorem mono (L : Layout n τ d) : Monotone L.rank := by
  intro x y h
  obtain ⟨i,x,rfl⟩ := L.cov x
  obtain ⟨j,y,rfl⟩ := L.cov y
  rw [rank_put,rank_put]
  exact le_of_not_gt (fun lt => (L.sep lt y x).not_ge h)

theorem has (L : Layout n τ d) {i} {z} (hz : L.rank z = τ i) :
    ∃ x, L.put i x = z := by
  obtain ⟨j,y,rfl⟩ := L.cov z
  rw [rank_put] at hz
  obtain rfl := τ.injective hz
  exact ⟨_,rfl⟩

def fiber (L : Layout n τ d) (i) : Fin (d i) ≃ {x // L.rank x = τ i} :=
  Equiv.ofBijective (fun x => ⟨L.put i x, L.rank_put i x⟩)
    ⟨fun _ _ h => (L.inc i).injective (congrArg Subtype.val h), fun z => by
      obtain ⟨x,he⟩ := L.has z.2
      exact ⟨x,Subtype.ext he⟩⟩

theorem size_eq {d' : Fin k → ℕ} (L : Layout n τ d) (M : Layout n τ d')
    (he : L.rank = M.rank) : d = d' := by
  funext i
  have e := Fintype.card_congr (L.fiber i)
  have e' := Fintype.card_congr (M.fiber i)
  simp only [Fintype.card_fin] at e e'
  rw [he] at e
  exact e.trans e'.symm

theorem unique (L M : Layout n τ d) (i) (x) : L.put i x = M.put i x := by
  let e := L.equiv.symm.trans M.equiv
  have eq (j) (y) : e (L.put j y) = M.put j y := by
    change M.equiv (L.equiv.symm (L.equiv ⟨j,y⟩)) = _
    rw [Equiv.symm_apply_apply]
    rfl
  have m : StrictMono e := by
    intro a b h
    obtain ⟨j,y,rfl⟩ := L.cov a
    obtain ⟨l,z,rfl⟩ := L.cov b
    rw [eq,eq]
    rcases lt_trichotomy (τ j) (τ l) with lt | h' | gt
    · exact M.sep lt _ _
    · obtain rfl := τ.injective h'
      exact M.inc _ ((L.inc _).lt_iff_lt.mp h)
    · exact ((L.sep gt _ _).not_ge h.le).elim
  exact (congrFun m.eq_id _).symm.trans (eq i x)

def build (τ : Perm k) (d : Fin k → ℕ) (s : ∑ i, d i = n) : Layout n τ d := by
  let f : Slots d → Lex (Fin k × ℕ) := fun x => toLex (τ x.1,x.2.val)
  have inj : Injective f := by
    rintro ⟨i,x⟩ ⟨j,y⟩ h
    have h' : (τ i,x.val) = (τ j,y.val) := congrArg ofLex h
    obtain rfl := τ.injective (congrArg Prod.fst h')
    obtain rfl := Fin.ext (congrArg Prod.snd h')
    rfl
  letI := LinearOrder.lift' f inj
  let e := (Fintype.orderIsoFinOfCardEq (Slots d) (k := n)
    (by simpa only [Slots,Fintype.card_sigma,Fintype.card_fin] using s)).symm
  refine ⟨fun i x => e ⟨i,x⟩, ?_, ?_, ?_⟩
  · intro i x y h
    apply e.strictMono
    exact Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl,h⟩)
  · intro i j h x y
    apply e.strictMono
    exact Prod.Lex.lt_iff.mpr (Or.inl h)
  · intro z
    obtain ⟨⟨i,x⟩,hz⟩ := e.surjective z
    exact ⟨i,x,hz⟩

def ofFiber (f : Fin n → Fin k) (mf : Monotone f) (τ : Perm k) (d : Fin k → ℕ)
    (e : ∀ i, Fin (d i) ≃o {x // f x = τ i}) : Layout n τ d where
  put := fun i x => (e i x).val
  inc := fun i _ _ h => (e i).strictMono h
  sep := fun {i j} h x y => mf.reflect_lt (by rw [(e i x).property,(e j y).property]; exact h)
  cov := fun z => by
    obtain ⟨i,hi⟩ := τ.surjective (f z)
    obtain ⟨x,hx⟩ := (e i).surjective ⟨z,hi.symm⟩
    exact ⟨i,x,congrArg Subtype.val hx⟩
end Layout

structure Diagram (σ : Perm n) (τ : Perm k) (d : Fin k → ℕ) (r : Patterns d) where
  pos : ∀ i, 0 < d i
  lhs : Layout n (one k) d
  rhs : Layout n τ d
  eq : ∀ i x, σ (lhs.put i x) = rhs.put i (r i x)

namespace Diagram
variable {r : Patterns d}

def proj (a : Diagram σ τ d r) : Proj σ τ where
  f := a.lhs.rank
  g := a.rhs.rank
  mf := a.lhs.mono
  mg := a.rhs.mono
  sf := a.lhs.ranks a.pos
  sg := a.rhs.ranks a.pos
  comm := fun x => by
    obtain ⟨i,x,rfl⟩ := a.lhs.cov x
    rw [a.eq,Layout.rank_put,Layout.rank_put]
    rfl

@[simp] theorem proj_put (a : Diagram σ τ d r) (i x) : a.proj.f (a.lhs.put i x) = i :=
  a.lhs.rank_put i x

theorem unique_perm {σ' : Perm n} (a : Diagram σ τ d r)
    (b : Diagram σ' τ d r) : σ = σ' := by
  apply Equiv.ext
  intro x
  obtain ⟨i,y,rfl⟩ := a.lhs.cov x
  rw [a.eq,a.lhs.unique b.lhs,b.eq,a.rhs.unique b.rhs]

theorem unique_pattern {r' : Patterns d} (a : Diagram σ τ d r)
    (b : Diagram σ τ d r') : r = r' := by
  funext i
  apply Equiv.ext
  intro x
  apply (a.rhs.inc i).injective
  rw [← a.eq,a.lhs.unique b.lhs,b.eq,a.rhs.unique b.rhs]

theorem inflate (τ : Perm k) (d : Fin k → ℕ) (r : Patterns d)
    (pos : ∀ i, 0 < d i) (s : ∑ i, d i = n) : ∃ σ : Perm n, Nonempty (Diagram σ τ d r) := by
  let a := Layout.build (one k) d s
  let b := Layout.build τ d s
  let e := Equiv.sigmaCongrRight r
  refine ⟨(a.equiv.symm.trans e).trans b.equiv, ⟨⟨pos,a,b,?_⟩⟩⟩
  intro i x
  change b.equiv (e (a.equiv.symm (a.equiv ⟨i,x⟩))) = _
  rw [Equiv.symm_apply_apply]
  rfl

theorem extract (p : Proj σ τ) :
    ∃ d, ∃ r : Patterns d, ∃ a : Diagram σ τ d r, a.proj.f = p.f := by
  let d (i) := Fintype.card {x // p.f x = i}
  let e (i) : {x // p.f x = i} ≃ {x // p.g x = τ i} :=
    σ.subtypeEquiv (fun x => by rw [p.comm,τ.injective.eq_iff])
  let A (i) := Fintype.orderIsoFinOfCardEq {x // p.f x = i} (k := d i) rfl
  let B (i) := Fintype.orderIsoFinOfCardEq {x // p.g x = τ i} (k := d i)
    (Fintype.card_congr (e i)).symm
  let r (i) : Perm (d i) := ((A i).toEquiv.trans (e i)).trans (B i).symm.toEquiv
  have pos (i) : 0 < d i := by
    obtain ⟨x,hx⟩ := p.sf i
    exact Fintype.card_pos_iff.mpr ⟨⟨x,hx⟩⟩
  let a := Layout.ofFiber p.f p.mf (one k) d A
  let b := Layout.ofFiber p.g p.mg τ d B
  have eq (i x) : σ (a.put i x) = b.put i (r i x) := by
    change ((e i) ((A i) x)).val = ((B i) ((B i).symm ((e i) ((A i) x)))).val
    rw [OrderIso.apply_symm_apply]
  refine ⟨d,r,⟨pos,a,b,eq⟩,?_⟩
  change a.rank = p.f
  funext x
  obtain ⟨i,y,rfl⟩ := a.cov x
  rw [a.rank_put]
  exact (A i y).property.symm

end Diagram
end
end SimpleTwoSided.Blocks
