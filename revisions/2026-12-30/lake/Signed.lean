import BridgeTriangular

namespace SimpleTwoSided.G21
open Bridge
noncomputable section

/-- The strict lower part of a pivot equation. -/
def lower (k i j : ℕ) (f : ℕ → ℕ → ℚ) : ℚ :=
  ∑ a ∈ (Finset.range (k+1)).erase i, ∑ b ∈ Finset.range (k+1), entryQ k i j f a b

theorem row {k i j : ℕ} (h : 2*i+j ≤ k) (f : ℕ → ℕ → ℚ) :
    probeQ i j (ratExpansion k f) = f i j + lower k i j f :=
  (probeQ_expansion k i j f).trans
    (((Finset.add_sum_erase _ _ (Finset.mem_range.mpr (show i < k+1 by omega))).symm).trans
      (congrArg (· + lower k i j f) (probeQ_row k i j f h)))

theorem lower_congr {k i j : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ a, a < i → ∀ b, 2*a+b ≤ k → f a b = g a b) :
    lower k i j f = lower k i j g :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b _ =>
    match Nat.lt_or_gt_of_ne (Finset.mem_erase.mp ha).1 with
    | .inl lt => if hv : 2*a+b ≤ k then by simp [entryQ, hv, h a lt b hv]
                 else by simp [entryQ, hv]
    | .inr lt => by simp [entryQ, Basis.above k.succ i j a b lt]

/-- Equality of the representative coefficients alone suffices. -/
theorem probes_unique {k : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ∀ i j, 2*i+j ≤ k →
      probeQ i j (ratExpansion k f) = probeQ i j (ratExpansion k g)) :
    ∀ i j, 2*i+j ≤ k → f i j = g i j :=
  fun i => Nat.strongRecOn (motive := fun a => ∀ b, 2*a+b ≤ k → f a b = g a b)
    i fun a ih b hab => add_right_cancel
      (calc
        f a b + lower k a b f = probeQ a b (ratExpansion k f) := (row hab f).symm
        _ = probeQ a b (ratExpansion k g) := h a b hab
        _ = g a b + lower k a b g := row hab g
        _ = g a b + lower k a b f := congrArg (g a b + ·) (lower_congr ih).symm)

theorem rat_unique {k : ℕ} {f g : ℕ → ℕ → ℚ}
    (h : ratExpansion k f = ratExpansion k g) :
    ∀ i j, 2*i+j ≤ k → f i j = g i j :=
  probes_unique fun i j _ => congrArg (probeQ i j) h

def castZ (f : ℕ → ℕ → ℤ) : ℕ → ℕ → ℚ := fun a b => f a b

theorem int_unique {k : ℕ} {f g : ℕ → ℕ → ℤ}
    (h : ratExpansion k (castZ f) = ratExpansion k (castZ g)) :
    ∀ i j, 2*i+j ≤ k → f i j = g i j :=
  fun i j hij => Rat.intCast_inj.mp (rat_unique h i j hij)

#print axioms rat_unique
#print axioms int_unique

/-- Forward substitution. Only entries on the triangle will be used. -/
def solve {R : Type} [Sub R] (L : ℕ → ℕ → (ℕ → ℕ → R) → R)
    (D : ℕ → ℕ → R) (i : ℕ) : ℕ → R :=
  Nat.strongRecOn (motive := fun _ => ℕ → R) i fun a prev b =>
    D a b - L a b (fun r => if h : r < a then prev r h else D r)

theorem solve_eq {R : Type} [Sub R] (L : ℕ → ℕ → (ℕ → ℕ → R) → R)
    (D : ℕ → ℕ → R) (i j : ℕ) :
    solve L D i j = D i j - L i j (fun r => if r < i then solve L D r else D r) := by
  simp only [solve, Nat.strongRecOn_eq (t := i), dite_eq_ite]

def lowerZ (k i j : ℕ) (f : ℕ → ℕ → ℤ) : ℤ :=
  ∑ a ∈ (Finset.range (k+1)).erase i, ∑ b ∈ Finset.range (k+1),
    if 2*a+b ≤ k then f a b * (Basis.probe i j (basis (k+1) a b) : ℤ) else 0

theorem cast_lowerZ (k i j : ℕ) (f : ℕ → ℕ → ℤ) :
    (lowerZ k i j f : ℚ) = lower k i j (castZ f) := by
  simp [lowerZ, lower, entryQ, castZ]

theorem eliminateQ (k : ℕ) (D : ℕ → ℕ → ℚ) (i j : ℕ) (h : 2*i+j ≤ k) :
    probeQ i j (ratExpansion k (solve (lower k) D)) = D i j :=
  let f := solve (lower k) D
  let g := fun a => if a < i then f a else D a
  have e : lower k i j g = lower k i j f :=
    lower_congr fun a ha b _ => congrFun (if_pos ha : g a = f a) b
  (row h f).trans ((congrArg₂ (· + ·) (solve_eq (lower k) D i j) e.symm).trans
    (sub_add_cancel _ _))

/-- Any signed integer data at the representatives have a unique interpolant
    on the index triangle, with no condition on signs or earlier rows. -/
theorem eliminateZ (k : ℕ) (D : ℕ → ℕ → ℤ) (i j : ℕ) (h : 2*i+j ≤ k) :
    probeQ i j (ratExpansion k (castZ (solve (lowerZ k) D))) = (D i j : ℚ) :=
  let f := solve (lowerZ k) D
  let g := fun a => if a < i then f a else D a
  have e : lower k i j (castZ g) = lower k i j (castZ f) :=
    lower_congr fun a ha b _ => congrArg (fun x : ℤ => (x : ℚ))
      (congrFun (if_pos ha : g a = f a) b)
  calc
    _ = (f i j : ℚ) + lower k i j (castZ f) := row h (castZ f)
    _ = ((D i j - lowerZ k i j g : ℤ) : ℚ) + (lowerZ k i j g : ℚ) :=
      congrArg₂ (· + ·) (congrArg (fun x : ℤ => (x : ℚ)) (solve_eq (lowerZ k) D i j))
        (e.symm.trans (cast_lowerZ k i j g).symm)
    _ = _ := by simp

#print axioms eliminateQ
#print axioms eliminateZ

end
end SimpleTwoSided.G21
