import Claim
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Interval.Set.OrdConnected

namespace SimpleTwoSided.Blocks
noncomputable section
open scoped Classical
open Function
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)
variable {n k l : ℕ} {σ : Perm n} {τ : Perm k} {ρ : Perm l}

/-- Two monotone rank maps witnessing the block quotient. -/
structure Proj (σ : Perm n) (τ : Perm k) where
  f : Fin n → Fin k
  g : Fin n → Fin k
  mf : Monotone f
  mg : Monotone g
  sf : Surjective f
  sg : Surjective g
  comm : ∀ x, g (σ x) = τ (f x)

def Proj.ident (σ : Perm n) : Proj σ σ where
  f := id
  g := id
  mf := monotone_id
  mg := monotone_id
  sf := surjective_id
  sg := surjective_id
  comm := fun _ => rfl

def Proj.comp (a : Proj σ τ) (b : Proj τ ρ) : Proj σ ρ where
  f := b.f ∘ a.f
  g := b.g ∘ a.g
  mf := b.mf.comp a.mf
  mg := b.mg.comp a.mg
  sf := b.sf.comp a.sf
  sg := b.sg.comp a.sg
  comm := fun x => by simp only [Function.comp_apply, a.comm, b.comm]

def Proj.inv (a : Proj σ τ) : Proj σ.symm τ.symm where
  f := a.g
  g := a.f
  mf := a.mg
  mg := a.mf
  sf := a.sg
  sg := a.sf
  comm := fun x => by simpa using (congrArg τ.symm (a.comm (σ.symm x))).symm

theorem Proj.le (a : Proj σ τ) : k ≤ n := by
  simpa using Fintype.card_le_of_surjective a.f a.sf

theorem induced {α β γ : Type} (f : α → β) (g : α → γ)
    (sf : Surjective f) (sg : Surjective g)
    (rel : ∀ x y, f x = f y ↔ g x = g y) :
    ∃ e : β ≃ γ, ∀ x, g x = e (f x) := by
  choose h hh using sf
  have eq (x) : g x = g (h (f x)) := (rel _ _).mp (hh _).symm
  have bi : Bijective (g ∘ h) := by
    constructor
    · intro x y he
      simpa only [hh] using (rel (h x) (h y)).mpr he
    · intro z
      obtain ⟨x,rfl⟩ := sg z
      exact ⟨f x, (eq x).symm⟩
  exact ⟨Equiv.ofBijective _ bi, eq⟩

theorem rank_eq {α : Type} [LinearOrder α] (f : α → Fin k) (g : α → Fin l)
    (sf : Surjective f) (sg : Surjective g) (mf : Monotone f) (mg : Monotone g)
    (rel : ∀ x y, f x = f y ↔ g x = g y) :
    k = l ∧ ∀ x, (f x).val = (g x).val := by
  obtain ⟨e,he⟩ := induced f g sf sg rel
  have h : k = l := by simpa using Fintype.card_congr e
  subst l
  have m : StrictMono e := by
    intro a b hab
    obtain ⟨x,rfl⟩ := sf a
    obtain ⟨y,rfl⟩ := sf b
    rw [← he, ← he]
    exact lt_of_le_of_ne (mg (mf.reflect_lt hab).le)
      (fun h => hab.ne ((rel _ _).mpr h))
  exact ⟨rfl, fun x => congrArg Fin.val ((congrFun m.eq_id (f x)).symm.trans (he x).symm)⟩

def inside (a d : ℕ) {n : ℕ} (x : Fin n) := a ≤ x.val ∧ x.val < a+d

def compress (a d : ℕ) (_hd : 2 ≤ d) (ha : a+d ≤ n) (i : Fin n) :
    Fin (n+1-d) :=
  ⟨if i.val < a then i.val else if i.val < a+d then a else i.val+1-d, by
    split_ifs <;> omega⟩

theorem compress_mono (a d : ℕ) (hd : 2 ≤ d) (ha : a+d ≤ n) :
    Monotone (compress a d hd ha) := by
  intro i j hij
  simp only [Fin.le_def, compress] at *
  split_ifs <;> omega

theorem compress_surj (a d : ℕ) (hd : 2 ≤ d) (ha : a+d ≤ n) :
    Surjective (compress a d hd ha) := by
  intro j
  by_cases h : j.val ≤ a
  · refine ⟨⟨j.val, by omega⟩, Fin.ext ?_⟩
    simp only [compress]
    split_ifs <;> omega
  · refine ⟨⟨j.val+d-1, by omega⟩, Fin.ext ?_⟩
    simp only [compress]
    split_ifs <;> omega

theorem compress_eq (a d : ℕ) (hd : 2 ≤ d) (ha : a+d ≤ n) (x y : Fin n) :
    compress a d hd ha x = compress a d hd ha y ↔
      x = y ∨ inside a d x ∧ inside a d y := by
  simp only [compress, inside, Fin.ext_iff]
  split_ifs <;> omega

theorem min_simple {σ : Perm n} {τ : Perm k} (u : Proj σ τ)
    (min : ∀ l, 2 ≤ l → ∀ ρ : Perm l, Proj σ ρ → k ≤ l) : simple τ := by
  intro a b d hd hl ha hb h
  let f := compress a d hd ha
  let g := compress b d hd hb
  have rel (x y : Fin k) : f x = f y ↔ g (τ x) = g (τ y) := by
    change compress _ _ _ _ _ = compress _ _ _ _ _ ↔ compress _ _ _ _ _ = compress _ _ _ _ _
    rw [compress_eq, compress_eq, τ.injective.eq_iff]
    simp only [inside, h x, h y]
  obtain ⟨ρ, e⟩ := induced f (g ∘ τ) (compress_surj a d hd ha)
    ((compress_surj b d hd hb).comp τ.surjective) rel
  have m := min (k+1-d) (by omega) ρ (u.comp ⟨f, g, compress_mono _ _ _ _,
    compress_mono _ _ _ _, compress_surj _ _ _ _, compress_surj _ _ _ _, e⟩)
  omega

theorem exists_simple (σ : Perm n) (hn : 2 ≤ n) :
    ∃ k, 2 ≤ k ∧ ∃ τ : Perm k, simple τ ∧ Nonempty (Proj σ τ) := by
  have h : ∃ k, 2 ≤ k ∧ ∃ τ : Perm k, Nonempty (Proj σ τ) :=
    ⟨n, hn, σ, ⟨Proj.ident σ⟩⟩
  obtain ⟨hk,τ,⟨u⟩⟩ := Nat.find_spec h
  exact ⟨_, hk, τ, min_simple u (fun l hl ρ a => Nat.find_min' h ⟨hl,ρ,⟨a⟩⟩), ⟨u⟩⟩
end
end SimpleTwoSided.Blocks
