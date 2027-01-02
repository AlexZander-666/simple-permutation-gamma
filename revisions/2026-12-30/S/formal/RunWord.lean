import Claim
import Mathlib.Data.Finset.Range
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Filter
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/- Independent check of the two slot capacities in PROOF.md §2.
   All positions, values and word symbols start at zero. -/
namespace SimpleTwoSided
namespace RunWord
open scoped Classical
noncomputable section
variable {n : ℕ}

def seq (π : Equiv.Perm (Fin n)) (r : ℕ) : ℕ :=
  if h : r < n then (π ⟨r,h⟩).val else 0

def drops (f : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((Finset.range k).filter (fun i => f (i+1) < f i)).card

def code (π : Equiv.Perm (Fin n)) (v : ℕ) : ℕ :=
  drops (seq π) (seq π.symm v)

theorem seq_fin (π : Equiv.Perm (Fin n)) (a : Fin n) :
    seq π a.val = (π a).val := by simp [seq]

theorem seq_lt (π : Equiv.Perm (Fin n)) {i : ℕ} (h : i<n) : seq π i<n := by
  simp only [seq, dif_pos h]
  exact (π ⟨i,h⟩).isLt

theorem seq_inv (π : Equiv.Perm (Fin n)) {i : ℕ} (h : i<n) :
    seq π (seq π.symm i) = i := by
  have hu : seq π.symm i = (π.symm ⟨i,h⟩).val := seq_fin π.symm ⟨i,h⟩
  rw [hu, seq_fin, Equiv.apply_symm_apply]

theorem seq_inj (π : Equiv.Perm (Fin n)) {i j : ℕ}
    (hi : i<n) (hj : j<n) (h : seq π i = seq π j) : i=j := by
  apply congrArg (fun a : Fin n => a.val) (π.injective (a₁ := ⟨i,hi⟩) (a₂ := ⟨j,hj⟩) ?_)
  apply Fin.ext
  exact (seq_fin π ⟨i,hi⟩).symm.trans (h.trans (seq_fin π ⟨j,hj⟩))

theorem drops_step (f : ℕ → ℕ) (i : ℕ) :
    drops f (i+1) = drops f i + if f (i+1)<f i then 1 else 0 := by
  unfold drops
  rw [Finset.range_add_one, Finset.filter_insert]
  split
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

theorem drops_mono (f : ℕ → ℕ) : Monotone (drops f) := by
  intro i j h
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono h))

theorem drops_le (f : ℕ → ℕ) (i : ℕ) : drops f i ≤ i := by
  exact (Finset.card_filter_le _ _).trans (Finset.card_range i).le

theorem desc_drops (π : Equiv.Perm (Fin n)) : desc π = drops (seq π) (n-1) := by
  unfold desc drops
  refine Finset.card_bij (fun r _ => r.val) ?_ ?_ ?_
  · intro r hr
    obtain ⟨q,hq,hlt⟩ := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [← hq, seq_fin, seq_fin]
    exact hlt
  · intro a _ b _ h
    exact Fin.ext h
  · intro i hi
    obtain ⟨hle,hlt⟩ := Finset.mem_filter.mp hi
    have h := Finset.mem_range.mp hle
    let r : Fin n := ⟨i,by omega⟩
    let q : Fin n := ⟨i+1,by omega⟩
    refine ⟨r,Finset.mem_filter.mpr ⟨Finset.mem_univ _,q,rfl,?_⟩,rfl⟩
    change (π q).val < (π r).val
    rw [← seq_fin, ← seq_fin]
    exact hlt

theorem same_run (π : Equiv.Perm (Fin n)) {i j : ℕ} (lt : i<j) (hj : j<n)
    (eq : drops (seq π) i = drops (seq π) j) : seq π i < seq π j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hi : i≤j := by omega
    have m := drops_mono (seq π) hi
    have u := drops_step (seq π) j
    have hne : seq π (j+1) ≠ seq π j :=
      fun e => Nat.succ_ne_self _ (seq_inj π hj (by omega) e)
    have h1 : seq π j < seq π (j+1) := by split at u <;> omega
    rcases hi.eq_or_lt with h|h
    · exact h.symm ▸ h1
    · apply lt_trans (ih h (by omega) ?_) h1
      split at u <;> omega

theorem code_bound (π : Equiv.Perm (Fin n)) {v : ℕ} (hv : v<n) :
    code π v ≤ desc π := by
  rw [desc_drops]
  exact drops_mono _ (Nat.le_sub_one_of_lt (seq_lt π.symm hv))

theorem code_order (π : Equiv.Perm (Fin n)) {u v : ℕ} (huv : u<v) (hv : v<n) :
    code π v < code π u ↔ seq π.symm v < seq π.symm u := by
  unfold code
  have hu : u<n := by omega
  constructor
  · intro h
    by_contra! hn
    exact (not_lt_of_ge (drops_mono _ hn)) h
  · intro h
    apply lt_of_le_of_ne (drops_mono _ h.le)
    intro e
    have t := same_run π h (seq_lt π.symm hu) e
    rw [seq_inv π hv, seq_inv π hu] at t
    omega

theorem inverse_stat (π : Equiv.Perm (Fin n)) :
    drops (code π) (n-1) = desc π.symm := by
  rw [desc_drops]
  unfold drops
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases h : i<n-1
  · rw [code_order π (Nat.lt_succ_self i) (by omega)]
  · simp [h]


theorem first_ne (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π) : seq π 0 ≠ 0 := by
  intro h
  apply sp 1 1 (n-1) (by omega) (by omega) (by omega) (by omega)
  intro r
  have z : r.val = 0 ↔ (π r).val = 0 := by
    rw [← seq_fin]
    exact ⟨fun e => e.symm ▸ h, fun e => seq_inj π r.isLt (by omega) (e.trans h.symm)⟩
  omega

theorem last_ne (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π) :
    seq π (n-1) ≠ n-1 := by
  intro h
  apply sp 0 0 (n-1) (by omega) (by omega) (by omega) (by omega)
  intro r
  have z : r.val = n-1 ↔ (π r).val = n-1 := by
    rw [← seq_fin]
    exact ⟨fun e => e.symm ▸ h, fun e => seq_inj π r.isLt (by omega) (e.trans h.symm)⟩
  omega

theorem no_pair (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π)
    {a b : ℕ} (ha : a+1<n) (hb : b+1<n) (h0 : seq π a = b)
    (h1 : seq π (a+1) = b+1) : False := by
  apply sp a b 2 (by omega) (by omega) (by omega) (by omega)
  intro r
  have e0 : r.val = a ↔ (π r).val = b := by
    rw [← seq_fin]
    exact ⟨fun e => e.symm ▸ h0, fun e => seq_inj π r.isLt (by omega) (e.trans h0.symm)⟩
  have e1 : r.val = a+1 ↔ (π r).val = b+1 := by
    rw [← seq_fin]
    exact ⟨fun e => e.symm ▸ h1, fun e => seq_inj π r.isLt ha (e.trans h1.symm)⟩
  omega

theorem code_first (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π) :
    0 < code π 0 := by
  let u := seq π.symm 0
  have hu : u<n := seq_lt _ (by omega)
  have e : seq π u=0 := seq_inv π (by omega)
  by_contra! h
  have eq : drops (seq π) 0 = drops (seq π) u := by
    change drops (seq π) u ≤ 0 at h
    have := drops_le (seq π) 0
    omega
  by_cases z : u=0
  · apply first_ne π hn sp
    rwa [z] at e
  · have := same_run π (by omega : 0<u) hu eq
    omega

theorem code_last (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π) :
    code π (n-1)<desc π := by
  let u := seq π.symm (n-1)
  have hu : u<n := seq_lt _ (by omega)
  have e : seq π u=n-1 := seq_inv π (by omega)
  apply lt_of_le_of_ne (code_bound π (by omega))
  rw [desc_drops]
  intro eq
  by_cases z : u=n-1
  · apply last_ne π hn sp
    rwa [z] at e
  · have := same_run π (by omega : u<n-1) (by omega) eq
    have h := seq_lt π (by omega : n-1<n)
    omega

theorem code_no_adjacent (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π)
    {i : ℕ} (hi : i+1<n) : code π i ≠ code π (i+1) := by
  let a := seq π.symm i
  let b := seq π.symm (i+1)
  have ha : a<n := seq_lt _ (by omega)
  have hb : b<n := seq_lt _ hi
  have ea : seq π a=i := seq_inv π (by omega)
  have eb : seq π b=i+1 := seq_inv π hi
  intro eq
  have hab : a<b := by
    have ne : a≠b := fun h => by rw [h] at ea; omega
    have nlt : ¬ b<a := fun h => (ne_of_lt ((code_order π (Nat.lt_succ_self i) hi).2 h)) eq.symm
    omega
  by_cases h : a+1=b
  · apply no_pair π hn sp (by omega) hi ea
    rwa [h]
  · have h1 := drops_mono (seq π) (by omega : a≤a+1)
    have h2 := drops_mono (seq π) (by omega : a+1≤b)
    change drops (seq π) a = drops (seq π) b at eq
    have h3 := same_run π (by omega : a<a+1) (by omega) (by omega)
    have h4 := same_run π (by omega : a+1<b) hb (by omega)
    omega

theorem capacity (f : ℕ → ℕ) (r d : ℕ)
    (bd : ∀ j≤r, f j ≤ d) (neq : ∀ j<r, f j ≠ f (j+1)) :
    f 0 + r ≤ f r + (d+1)*drops f r ∧
    f r + r ≤ f 0 + (d+1)*(r-drops f r) := by
  induction r with
  | zero => simp [drops]
  | succ k ih =>
    obtain ⟨ha,hb⟩ := ih (fun j hj => bd j (by omega)) (fun j hj => neq j (by omega))
    have hk := bd k (by omega)
    have hl := bd (k+1) (by omega)
    have he := neq k (by omega)
    have hd := drops_le f k
    rw [drops_step]
    split
    · rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_add_right]
      omega
    · rw [Nat.add_zero (drops f k), show k+1-drops f k = k-drops f k + 1 by omega, Nat.mul_add, Nat.mul_one]
      omega

theorem support (π : Equiv.Perm (Fin n)) (hn : 4≤n) (sp : simple π) :
    n+2 ≤ (desc π+1)*(desc π.symm+1) ∧
    n ≤ (desc π+1)*(n-desc π.symm) := by
  obtain ⟨h1,h2⟩ := capacity (code π) (n-1) (desc π)
    (fun _ h => code_bound π (by omega))
    (fun _ h => code_no_adjacent π hn sp (by omega))
  rw [inverse_stat] at h1 h2
  have f := code_first π hn sp
  have l := code_last π hn sp
  have z := code_bound π (by omega : 0<n)
  have h := drops_le (seq π.symm) (n-1)
  rw [← desc_drops] at h
  constructor
  · rw [Nat.mul_add, Nat.mul_one]
    omega
  · rw [show n-desc π.symm = (n-1-desc π.symm)+1 by omega, Nat.mul_add, Nat.mul_one]
    omega


def decode (size : ℕ) (w : ℕ → ℕ) (v : ℕ) : ℕ :=
  ((Finset.range size).filter (fun u => w u < w v ∨ (w u = w v ∧ u<v))).card

theorem code_key (π : Equiv.Perm (Fin n)) {u v : ℕ} (hu : u<n) (hv : v<n) :
    (code π u < code π v ∨ (code π u = code π v ∧ u<v)) ↔ seq π.symm u < seq π.symm v := by
  rcases Nat.lt_trichotomy u v with h|h|h
  · have hr := code_order π h hv
    have ne : seq π.symm u ≠ seq π.symm v :=
      fun he => h.ne (seq_inj π.symm hu hv he)
    omega
  · subst v; simp
  · have hr := code_order π h hu
    omega

theorem decode_code (π : Equiv.Perm (Fin n)) {v : ℕ} (hv : v<n) :
    decode n (code π) v = seq π.symm v := by
  unfold decode
  let m := seq π.symm v
  change _ = m
  conv_rhs => rw [← Finset.card_range m]
  refine Finset.card_bij (fun u _ => seq π.symm u) ?_ ?_ ?_
  · intro u hu
    obtain ⟨h,hh⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_range.mpr ((code_key π (Finset.mem_range.mp h) hv).mp hh)
  · intro u hu a ha h
    exact seq_inj π.symm (Finset.mem_range.mp (Finset.mem_filter.mp hu).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp ha).1) h
  · intro i hi
    have h1 := Finset.mem_range.mp hi
    have h2 : i<n := lt_trans h1 (seq_lt π.symm hv)
    have h3 : seq π.symm (seq π i) = i := seq_inv π.symm h2
    refine ⟨seq π i,?_,h3⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (seq_lt π h2),
      (code_key π (seq_lt π h2) hv).mpr (h3.symm ▸ h1)⟩

theorem code_injective (size : ℕ) : Function.Injective (@code size) := by
  intro π σ h
  have hinv : π.symm = σ.symm := by
    ext u
    have hw : seq π.symm u.val = seq σ.symm u.val := by
      rw [← decode_code π u.isLt, ← decode_code σ u.isLt, h]
    rw [seq_fin, seq_fin] at hw
    exact hw
  exact congrArg Equiv.symm hinv

theorem code_on_seq (π : Equiv.Perm (Fin n)) {i : ℕ} (hi : i<n) :
    code π (seq π i) = drops (seq π) i := by
  unfold code
  rw [show seq π.symm (seq π i) = i from seq_inv π.symm hi]

theorem code_outside (π : Equiv.Perm (Fin n)) {v : ℕ} (hv : n≤v) : code π v=0 := by
  unfold code
  rw [show seq π.symm v=0 by simp [seq, Nat.not_lt.mpr hv]]
  simp [drops]

/-- The rank of each letter must give the inverse of a simple permutation.
    In the resulting order the first letter is zero, and the label advances
    by one exactly at a descent. The out-of-range zero is canonical padding. -/
def legal (size : ℕ) (w : ℕ → ℕ) : Prop :=
  (∀ v, size≤v → w v=0) ∧
  ∃ π : Equiv.Perm (Fin size), simple π ∧
    (∀ v, v<size → decode size w v=seq π.symm v) ∧
    (0<size → w (seq π 0)=0) ∧
    ∀ i, i+1<size → w (seq π (i+1)) =
      w (seq π i) + if seq π (i+1) < seq π i then 1 else 0

theorem legal_code (π : Equiv.Perm (Fin n)) (sp : simple π) : legal n (code π) := by
  refine ⟨fun _ h => code_outside π h, π, sp, fun _ h => decode_code π h, ?_, ?_⟩
  · intro h
    rw [code_on_seq π h]
    simp [drops]
  · intro i h
    rw [code_on_seq π h, code_on_seq π (by omega : i<n), drops_step]

theorem legal_exists_unique (w : ℕ → ℕ) (hw : legal n w) :
    ∃! π : Equiv.Perm (Fin n), simple π ∧ code π=w := by
  obtain ⟨out,π,sp,_,start,step⟩ := hw
  have h : ∀ i, i<n → w (seq π i) = drops (seq π) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      simp [start hi,drops]
    | succ i ih =>
      intro hi
      rw [step i hi, ih (by omega), drops_step]
  have eq : code π=w := by
    funext v
    by_cases hv : v<n
    · have t := h _ (seq_lt π.symm hv)
      rw [seq_inv π hv] at t
      exact t.symm
    · exact (code_outside π (by omega : n≤v)).trans (out v (by omega)).symm
  exact ⟨π,⟨sp,eq⟩,fun _ hh => code_injective n (hh.2.trans eq.symm)⟩

theorem final_label (π : Equiv.Perm (Fin n)) (hn : 0<n) :
    code π (seq π (n-1)) = desc π := by
  rw [code_on_seq π (by omega : n-1<n),desc_drops]

end
end RunWord
end SimpleTwoSided

