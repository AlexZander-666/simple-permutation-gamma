import Claim
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Fin.Basic

namespace SimpleTwoSided.Grid
noncomputable section
open scoped Classical
open Equiv

abbrev Weak (n : ℕ) (α : Type) [LinearOrder α] :=
  {f : Fin n → α // Monotone f}

def toSym {n : ℕ} {α : Type} [LinearOrder α] (f : Weak n α) : Sym α n :=
  ⟨List.ofFn f.val, by simp⟩

theorem card_weak (n : ℕ) (α : Type) [LinearOrder α] [Fintype α] :
    Fintype.card (Weak n α) = Nat.multichoose (Fintype.card α) n := by
  rw [← Sym.card_sym_eq_multichoose]
  apply Fintype.card_congr
  apply Equiv.ofBijective toSym
  constructor
  · intro f g h
    have hp : List.Perm (List.ofFn f.val) (List.ofFn g.val) :=
      Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
    exact Subtype.ext <| List.ofFn_injective <|
      hp.eq_of_pairwise' f.property.sortedLE_ofFn.pairwise g.property.sortedLE_ofFn.pairwise
  · rintro ⟨s, hs⟩
    change Multiset.card s = n at hs
    subst n
    let l := s.sort (· ≤ ·)
    have hl : l.length = Multiset.card s := Multiset.length_sort _
    have he : List.ofFn (fun i : Fin (Multiset.card s) => l.get (i.cast hl.symm)) = l :=
      (List.ofFn_congr hl _).symm.trans (List.ofFn_get l)
    refine ⟨⟨fun i => l.get (i.cast hl.symm), List.sortedLE_ofFn_iff.mp (?_)⟩, ?_⟩
    · rw [he]
      exact (Multiset.pairwise_sort _ _).sortedLE
    · apply Subtype.ext
      change (↑(List.ofFn (fun i : Fin (Multiset.card s) => l.get (i.cast hl.symm))) : Multiset α) = s
      rw [he]
      exact Multiset.sort_eq _ _

variable {n a b : ℕ}

def Good (σ : Perm (Fin n)) (f : Fin n → Fin a) : Prop :=
  Monotone f ∧ ∀ i j, i < j → f i = f j → σ i < σ j

abbrev Labels (σ : Perm (Fin n)) (a : ℕ) := {f : Fin n → Fin a // Good σ f}
abbrev Data (n a b : ℕ) := Σ σ : Perm (Fin n), Labels σ a × Labels σ.symm b

def encode (d : Data n a b) : Weak n (Fin a ×ₗ Fin b) :=
  ⟨fun i => toLex (d.2.1.val i, d.2.2.val (d.1 i)), by
    intro i j hij
    apply Prod.Lex.toLex_le_toLex'.mpr
    refine ⟨d.2.1.property.1 hij, fun h => d.2.2.property.1 ?_⟩
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    exact (d.2.1.property.2 i j hlt h).le⟩

def rows (f : Weak n (Fin a ×ₗ Fin b)) (i : Fin n) := (ofLex (f.val i)).1
def cols (f : Weak n (Fin a ×ₗ Fin b)) (i : Fin n) := (ofLex (f.val i)).2

def decode (f : Weak n (Fin a ×ₗ Fin b)) : Data n a b :=
  let σ := Tuple.sort (cols f)
  ⟨σ.symm, ⟨rows f, by
    refine ⟨fun _ _ h => (Prod.Lex.le_iff'.mp (f.property h)).1, ?_⟩
    intro i j hij he
    have hc : cols f i ≤ cols f j := (Prod.Lex.le_iff'.mp (f.property hij.le)).2 he
    by_contra! h
    have hlt := lt_of_le_of_ne h (by simpa using hij.ne')
    have hm := Tuple.monotone_sort (cols f) h
    change cols f (σ (σ.symm j)) ≤ cols f (σ (σ.symm i)) at hm
    simp only [apply_symm_apply] at hm
    have ht := (Tuple.eq_sort_iff.mp (show σ = Tuple.sort (cols f) from rfl)).2
      _ _ hlt (by simp [le_antisymm hm hc])
    exact hij.not_ge (by simpa using ht.le)⟩,
    ⟨cols f ∘ σ, Tuple.eq_sort_iff.mp (show σ = Tuple.sort (cols f) from rfl)⟩⟩

theorem data_ext (d e : Data n a b) (hσ : d.1 = e.1) (hr : d.2.1.val = e.2.1.val)
    (hc : d.2.2.val = e.2.2.val) : d = e := by
  rcases d with ⟨σ,r,c⟩
  rcases e with ⟨τ,r',c'⟩
  change σ = τ at hσ
  subst τ
  exact congrArg (Sigma.mk σ) (Prod.ext (Subtype.ext hr) (Subtype.ext hc))

theorem decode_encode (d : Data n a b) : decode (encode d) = d := by
  rcases d with ⟨σ, ⟨r, hr⟩, ⟨c, hc⟩⟩
  have hsort : Tuple.sort (c ∘ σ) = σ.symm := by
    symm
    apply Tuple.eq_sort_iff.mpr
    simpa [Good, Function.comp_def] using hc
  apply data_ext
  · change (Tuple.sort (c ∘ σ)).symm = σ
    rw [hsort, symm_symm]
  · rfl
  · change (c ∘ σ) ∘ (Tuple.sort (c ∘ σ)) = c
    rw [hsort]
    funext i
    simp

theorem encode_decode (f : Weak n (Fin a ×ₗ Fin b)) : encode (decode f) = f := by
  apply Subtype.ext
  funext i
  simp [encode, decode, rows, cols]

theorem card_grid (n a b : ℕ) :
    (∑ σ : Perm (Fin n), Fintype.card (Labels σ a) * Fintype.card (Labels σ.symm b)) =
    Nat.multichoose (a*b) n := by
  let e : Data n a b ≃ Weak n (Fin a ×ₗ Fin b) := ⟨encode, decode, decode_encode, encode_decode⟩
  have h := Fintype.card_congr e
  rw [card_weak] at h
  simpa [Data, Fintype.card_sigma, Fintype.card_prod] using h

end
end SimpleTwoSided.Grid
