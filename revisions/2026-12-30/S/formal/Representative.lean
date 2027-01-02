import Cells

namespace SimpleTwoSided.G21
open Bridge
noncomputable section

/-- Reachability by swapping coordinates and simultaneously complementing them. -/
inductive Reach (k d e : ℕ) : ℕ → ℕ → Prop
  | start : Reach k d e d e
  | swap {a b : ℕ} : Reach k d e a b → Reach k d e b a
  | reflect {a b : ℕ} : Reach k d e a b → Reach k d e (k-a) (k-b)

theorem reach_bounds {k d e a b : ℕ} (hd : d ≤ k) (he : e ≤ k) (h : Reach k d e a b) :
    (a=d ∧ b=e) ∨ (a=e ∧ b=d) ∨ (a=k-d ∧ b=k-e) ∨ (a=k-e ∧ b=k-d) :=
  Reach.rec (motive := fun x y _ =>
      (x=d ∧ y=e) ∨ (x=e ∧ y=d) ∨ (x=k-d ∧ y=k-e) ∨ (x=k-e ∧ y=k-d))
    (Or.inl ⟨rfl, rfl⟩) (fun _ ih => by omega) (fun _ ih => by omega) h

theorem representative {k d e : ℕ} (hd : d ≤ k) (he : e ≤ k) :
    ∃! r : ℕ × ℕ, Reach k d e r.1 r.2 ∧ r.1 ≤ r.2 ∧ r.1+r.2 ≤ k :=
  have ex : ∃ a b, Reach k d e a b ∧ a ≤ b ∧ a+b ≤ k :=
    if hs : d+e ≤ k then
      if h : d ≤ e then ⟨d,e,.start,h,hs⟩
      else ⟨e,d,.swap .start,by omega,by omega⟩
    else if h : d ≤ e then ⟨k-e,k-d,.swap (.reflect .start),by omega,by omega⟩
      else ⟨k-d,k-e,.reflect .start,by omega,by omega⟩
  let ⟨a,b,hab,h1,h2⟩ := ex
  ⟨(a,b), ⟨hab,h1,h2⟩, fun ⟨x,y⟩ ⟨hxy,h3,h4⟩ =>
    have ha := reach_bounds hd he hab
    have hx := reach_bounds hd he (show Reach k d e x y from hxy)
    have hl : x ≤ y := h3
    have hs : x+y ≤ k := h4
    Prod.ext (show x=a by omega) (show y=b by omega)⟩

theorem lowest_row {k a b : ℕ} (hv : 2*a+b ≤ k) (d e : ℕ) (hd : d ≤ a) :
    cell d e (liftP (basis (k+1) a b)) = if d=a ∧ e=a+b then 1 else 0 :=
  have hs : Square k (liftP (basis (k+1) a b)) :=
    by simpa only [lift_basis, Nat.add_sub_cancel] using
      (product_square (i := a) (j := b) (l := k-2*a-b) (k := k) (by omega))
  have earlier (x y : ℕ) (hlt : x < a) (hxy : x ≤ y) :
      cell x y (liftP (basis (k+1) a b)) = 0 :=
    by simpa only [cell, probeQ, Nat.add_sub_of_le hxy, Basis.above (k+1) x (y-x) a b hlt,
      Nat.cast_zero] using probeQ_lift x (y-x) (basis (k+1) a b)
  if h : e < d then
    (hs.swap d e).trans ((earlier e d (by omega) (by omega)).trans (if_neg (by omega)).symm)
  else if h' : d < a then (earlier d e h' (by omega)).trans (if_neg (by omega)).symm
  else
    have he : a ≤ e := by omega
    have ed : d = a := by omega
    have hiff : e-a=b ↔ e=a+b := by omega
    by simpa [cell, probeQ, ed, Nat.add_sub_of_le he, Basis.pivot, hiff]
      using probeQ_lift a (e-a) (basis (k+1) a b)

#print axioms representative
#print axioms lowest_row
end
end SimpleTwoSided.G21
