import Cells
import RunWord

namespace SimpleTwoSided.G21
noncomputable section
open scoped Classical
open RunWord Bridge
variable {n : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def compVal (π : Perm n) : Perm n := π.trans Fin.revPerm
def compPos (π : Perm n) : Perm n := Fin.revPerm.trans π

theorem compVal_inv : Function.Involutive (@compVal n) :=
  fun π => Equiv.ext fun i => Fin.rev_rev (π i)

theorem compVal_symm (π : Perm n) : (compVal π).symm = compPos π.symm := by
  simp [compVal, compPos]

theorem simple_inv {π : Perm n} (h : simple π) : simple π.symm :=
  fun a b k hk hkn ha hb bad => h b a k hk hkn hb ha fun i =>
    by simpa using (bad (π i)).symm

theorem simple_comp {π : Perm n} (h : simple π) : simple (compVal π) :=
  fun a b k hk hkn ha hb bad => h a (n-(b+k)) k hk hkn ha (by omega) fun i =>
    (bad i).trans (show (b ≤ n - ((π i).val + 1) ∧ n - ((π i).val + 1) < b+k) ↔
       (n-(b+k) ≤ (π i).val ∧ (π i).val < n-(b+k)+k) by omega)

theorem bound (π : Perm n) : desc π ≤ n-1 :=
  (desc_drops π).le.trans (drops_le _ _)

theorem seq_val (π : Perm n) {i : ℕ} (hi : i < n) :
    seq (compVal π) i = n-(seq π i + 1) :=
  by simp [seq, hi, compVal, Fin.val_rev]

theorem seq_pos (π : Perm n) {i : ℕ} (hi : i < n) :
    seq (compPos π) i = seq π (n-(i+1)) :=
  (seq_fin (compPos π) ⟨i,hi⟩).trans (seq_fin π (Fin.rev ⟨i,hi⟩)).symm

theorem val_flip (π : Perm n) (i : ℕ) (hi : i < n-1) :
    (seq (compVal π) (i+1) < seq (compVal π) i) ↔
      ¬ (seq π (i+1) < seq π i) :=
  have a : i < n := by omega
  have b : i+1 < n := by omega
  have ha := seq_lt π a
  have hb := seq_lt π b
  have hab : seq π i ≠ seq π (i+1) := fun e => (show i ≠ i+1 by omega) (seq_inj π a b e)
  have ea := seq_val π a
  have eb := seq_val π b
  by omega

theorem pos_flip (π : Perm n) (i : ℕ) (hi : i < n-1) :
    (seq (compPos π) (n-1-1-i+1) < seq (compPos π) (n-1-1-i)) ↔
      ¬ (seq π (i+1) < seq π i) :=
  have ha := seq_pos π (show n-1-1-i < n by omega)
  have hb := seq_pos π (show n-1-1-i+1 < n by omega)
  have ea := ha.trans (congrArg (seq π) (show n-(n-1-1-i+1) = i+1 by omega))
  have eb := hb.trans (congrArg (seq π) (show n-(n-1-1-i+1+1) = i by omega))
  have hab : seq π i ≠ seq π (i+1) := fun e => (show i ≠ i+1 by omega)
    (seq_inj π (show i < n by omega) (show i+1 < n by omega) e)
  by omega

def flag (π : Perm n) (i : ℕ) : ℕ := if seq π (i+1) < seq π i then 1 else 0

theorem desc_sum (π : Perm n) : desc π = ∑ i ∈ Finset.range (n-1), flag π i :=
  (desc_drops π).trans (Finset.card_filter _ _)

theorem flip_sum (π σ : Perm n) (r : ℕ → ℕ)
    (hs : ∑ i ∈ Finset.range (n-1), flag σ (r i) = ∑ i ∈ Finset.range (n-1), flag σ i)
    (h : ∀ i < n-1, (seq σ (r i+1) < seq σ (r i)) ↔ ¬ (seq π (i+1) < seq π i)) :
    desc σ = n-1-desc π :=
  have step (i : ℕ) (hi : i ∈ Finset.range (n-1)) : flag σ (r i) + flag π i = 1 :=
    if he : seq π (i+1) < seq π i then by simp [flag, h i (Finset.mem_range.mp hi), he]
    else by simp [flag, h i (Finset.mem_range.mp hi), he]
  have e : desc σ + desc π = n-1 :=
    calc
      _ = (∑ i ∈ Finset.range (n-1), flag σ (r i)) + ∑ i ∈ Finset.range (n-1), flag π i :=
        congrArg₂ (· + ·) ((desc_sum σ).trans hs.symm) (desc_sum π)
      _ = ∑ i ∈ Finset.range (n-1), (flag σ (r i) + flag π i) := Finset.sum_add_distrib.symm
      _ = ∑ _i ∈ Finset.range (n-1), 1 := Finset.sum_congr rfl step
      _ = _ := by simp
  by omega

theorem desc_val (π : Perm n) : desc (compVal π) = n-1-desc π :=
  flip_sum π _ id rfl (val_flip π)

theorem desc_inv_val (π : Perm n) : desc (compVal π).symm = n-1-desc π.symm :=
  (congrArg desc (compVal_symm π)).trans
    (flip_sum π.symm _ (fun i => n-1-1-i) (Finset.sum_range_reflect _ _) (pos_flip π.symm))

def hit (d e : ℕ) (π : Perm n) : ℚ :=
  if simple π ∧ d=desc π ∧ e=desc π.symm then 1 else 0

theorem cell_enum (n d e : ℕ) : cell d e (enumQ n) = ∑ π : Perm n, hit d e π :=
  have eq : enumQ n = ∑ π : Perm n, if simple π then u^desc π * v^desc π.symm else 0 :=
    by simp only [enumQ, enumerator, map_sum, apply_ite (MvPolynomial.map (Nat.castRingHom ℚ) : P →+* Q), map_zero, map_mul, map_pow,
      liftP, s, t, MvPolynomial.map_X, u, v]
  (congrArg (cell d e) eq).trans ((cell_sum _ _ _ _).trans (Finset.sum_congr rfl fun π _ =>
    if h : simple π then by simp [h, hit, cell_mono] else by simp [h, hit, cell]))

theorem hit_swap (π : Perm n) (d e : ℕ) : hit d e π.symm = hit e d π :=
  have h : simple π.symm ↔ simple π := ⟨simple_inv, simple_inv⟩
  by simp only [hit, h, Equiv.symm_symm, and_comm]

theorem hit_comp (π : Perm n) (d e : ℕ) (hd : d ≤ n-1) (he : e ≤ n-1) :
    hit d e (compVal π) = hit (n-1-d) (n-1-e) π :=
  have h : simple (compVal π) ↔ simple π :=
    ⟨fun h' => compVal_inv π ▸ simple_comp h', simple_comp⟩
  have a := bound π
  have b := bound π.symm
  have hd' : d = n-1-desc π ↔ n-1-d = desc π := by omega
  have he' : e = n-1-desc π.symm ↔ n-1-e = desc π.symm := by omega
  by simp only [hit, h, desc_val, desc_inv_val, hd', he']

theorem enum_square (n : ℕ) : Square (n-1) (enumQ n) :=
  ⟨fun d e ho => (cell_enum n d e).trans (Finset.sum_eq_zero fun π _ =>
    have a := bound π
    have b := bound π.symm
    if_neg (show ¬ (simple π ∧ d=desc π ∧ e=desc π.symm) by omega)),
   fun d e =>
    let inv : Equiv.Perm (Perm n) :=
      Function.Involutive.toPerm (fun π : Perm n => π.symm) fun _ => rfl
    (cell_enum n d e).trans ((Equiv.sum_comp inv (hit d e)).symm.trans
      ((Finset.sum_congr rfl fun π _ => hit_swap π d e).trans (cell_enum n e d).symm)),
   fun d e hd he =>
    let cmp := Function.Involutive.toPerm (@compVal n) compVal_inv
    (cell_enum n d e).trans ((Equiv.sum_comp cmp (hit d e)).symm.trans
      ((Finset.sum_congr rfl fun π _ => hit_comp π d e hd he).trans
       (cell_enum n (n-1-d) (n-1-e)).symm))⟩

def gammaZ (n : ℕ) : ℕ → ℕ → ℤ :=
  solve (lowerZ (n-1)) (fun i j => (Basis.probe i j (enumerator n) : ℤ))

/-- Independent of the archived positivity theorem. -/
theorem enum_signed (n : ℕ) :
    enumQ n = ratExpansion (n-1) (castZ (gammaZ n)) :=
  fullZ (enum_square n) (fun i j => (Basis.probe i j (enumerator n) : ℤ))
    fun i j _ => by simpa only [enumQ, Int.cast_natCast] using probeQ_lift i j (enumerator n)

theorem recover_signed {k : ℕ} {f : ℕ → ℕ → ℚ}
    (h : enumQ (k+1) = ratExpansion k f) :
    ∀ i j, 2*i+j ≤ k → f i j = (gammaZ (k+1) i j : ℚ) :=
  rat_unique (h.symm.trans (enum_signed (k+1)))

#print axioms enum_square
#print axioms enum_signed
#print axioms recover_signed
end
end SimpleTwoSided.G21
