import Signed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

namespace SimpleTwoSided.G21
open Bridge Polynomial
noncomputable section

def cell (d e : ℕ) (F : Q) : ℚ := ((evQ F).coeff d).coeff e

theorem cell_sum {α : Type} (s : Finset α) (f : α → Q) (d e : ℕ) :
    cell d e (∑ a ∈ s, f a) = ∑ a ∈ s, cell d e (f a) := by
  simp only [cell, map_sum, Polynomial.finsetSum_coeff]

theorem cell_scale (r : ℚ) (F : Q) (d e : ℕ) :
    cell d e (MvPolynomial.C r * F) = r * cell d e F := by
  simp only [cell, map_mul, evQ, MvPolynomial.eval₂Hom_C, RingHom.comp_apply,
    coeff_C_mul]

theorem cell_mono (d e a b : ℕ) :
    cell d e (u^a * v^b) = if d=a ∧ e=b then 1 else 0 :=
  have hx : evQ u = X := MvPolynomial.eval₂Hom_X' _ _ _
  have hy : evQ v = C X := MvPolynomial.eval₂Hom_X' _ _ _
  by simp only [map_mul evQ, map_pow evQ, cell, hx, hy, ← C_pow, mul_comm (X ^ a : BQ), coeff_C_mul_X_pow,
    apply_ite (fun x : Polynomial ℚ => x.coeff e), coeff_zero, coeff_X_pow, ite_and]

theorem exp_eq (m n : Fin 2 →₀ ℕ) :
    m = n ↔ n 0 = m 0 ∧ n 1 = m 1 :=
  ⟨fun h => ⟨congrArg (· 0) h.symm, congrArg (· 1) h.symm⟩,
    fun h => Finsupp.ext fun i =>
      if hi : i = 0 then hi.symm ▸ h.1.symm
      else (show i = 1 by omega).symm ▸ h.2.symm⟩

theorem cell_coeff (m : Fin 2 →₀ ℕ) (F : Q) :
    cell (m 0) (m 1) F = MvPolynomial.coeff m F :=
  MvPolynomial.induction_on' (P := fun f => cell (m 0) (m 1) f = MvPolynomial.coeff m f) F
    (fun n r =>
      have hm : MvPolynomial.monomial n r = MvPolynomial.C r * (u^(n 0) * v^(n 1)) := by
        simp [MvPolynomial.monomial_eq,
          n.prod_fintype (fun i a => (MvPolynomial.X i : Q)^a) (fun _ => pow_zero _),
          Fin.prod_univ_two, u, v]
      (congrArg (cell (m 0) (m 1)) hm).trans
        ((cell_scale _ _ _ _).trans (by
          simp [cell_mono, MvPolynomial.coeff_monomial, exp_eq n m, mul_ite])))
    (fun f g hf hg => by simpa [cell] using congrArg₂ (· + ·) hf hg)

theorem cells_ext {F G : Q} (h : ∀ d e, cell d e F = cell d e G) : F = G :=
  MvPolynomial.ext F G fun m =>
    (cell_coeff m F).symm.trans ((h _ _).trans (cell_coeff m G))

def piece (i j l a b : ℕ) : Q :=
  MvPolynomial.C ((j.choose a : ℚ) * l.choose b) *
    (u^(i+a+b) * v^(i+(j-a)+b))

theorem piece_mul (i j l a b : ℕ) :
    p^i * (u^a * v^(j-a) * (j.choose a : Q)) *
      (p^b * (1 : Q)^(l-b) * (l.choose b : Q)) = piece i j l a b := by
  simp only [piece, p, mul_pow, pow_add, map_mul, map_natCast, one_pow, mul_one]
  ring

theorem basis_pieces (i j l : ℕ) :
    p^i * y^j * z^l =
    ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (l+1), piece i j l a b :=
  by
    simp only [y, z, add_comm (1 : Q) p, add_pow, Finset.mul_sum, Finset.sum_mul, piece_mul]
    exact Finset.sum_comm

theorem piece_cell (i j l a b d e : ℕ) :
    cell d e (piece i j l a b) =
      (j.choose a : ℚ) * l.choose b * (if d=i+a+b ∧ e=i+(j-a)+b then 1 else 0) :=
  (cell_scale _ _ _ _).trans (congrArg ((j.choose a : ℚ) * l.choose b * ·) (cell_mono _ _ _ _))

theorem piece_swap (i j l a b d e : ℕ) (ha : a ≤ j) :
    cell d e (piece i j l (j-a) b) = cell e d (piece i j l a b) := by
  simp only [piece_cell, Nat.choose_symm ha, Nat.sub_sub_self ha, and_comm]

theorem piece_reflect (i j l a b d e k : ℕ) (hk : 2*i+j+l=k)
    (ha : a ≤ j) (hb : b ≤ l) (hd : d ≤ k) (he : e ≤ k) :
    cell d e (piece i j l (j-a) (l-b)) = cell (k-d) (k-e) (piece i j l a b) :=
  have h : (d=i+(j-a)+(l-b) ∧ e=i+(j-(j-a))+(l-b)) ↔
      (k-d=i+a+b ∧ k-e=i+(j-a)+b) := by omega
  by simp only [piece_cell, Nat.choose_symm ha, Nat.choose_symm hb, h]

theorem piece_out (i j l a b d e k : ℕ) (hk : 2*i+j+l=k)
    (ha : a ≤ j) (hb : b ≤ l) (ho : k < d ∨ k < e) :
    cell d e (piece i j l a b) = 0 :=
  have h : ¬(d=i+a+b ∧ e=i+(j-a)+b) := by omega
  by simp only [piece_cell, if_neg h, mul_zero]

structure Square (k : ℕ) (F : Q) : Prop where
  outside : ∀ d e, k < d ∨ k < e → cell d e F = 0
  swap : ∀ d e, cell d e F = cell e d F
  reflect : ∀ d e, d ≤ k → e ≤ k → cell d e F = cell (k-d) (k-e) F

theorem refl_sum {R : Type} [AddCommMonoid R] {n : ℕ} {f g : ℕ → R}
    (h : ∀ a, a ≤ n → f (n-a) = g a) :
    ∑ a ∈ Finset.range (n+1), f a = ∑ a ∈ Finset.range (n+1), g a :=
  (Finset.sum_range_reflect f (n+1)).symm.trans
    (Finset.sum_congr rfl fun a ha => h a (Nat.le_of_lt_succ (Finset.mem_range.mp ha)))

theorem product_square {i j l k : ℕ} (hk : 2*i+j+l=k) :
    Square k (p^i*y^j*z^l) :=
  have E (d e : ℕ) : cell d e (p^i*y^j*z^l) =
      ∑ a ∈ Finset.range (j+1), ∑ b ∈ Finset.range (l+1), cell d e (piece i j l a b) :=
    by simp only [basis_pieces, cell_sum]
  ⟨fun d e h => (E d e).trans (Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb =>
     piece_out i j l a b d e k hk (Nat.le_of_lt_succ (Finset.mem_range.mp ha))
       (Nat.le_of_lt_succ (Finset.mem_range.mp hb)) h),
   fun d e => (E d e).trans (Eq.trans (refl_sum fun a ha =>
     Finset.sum_congr rfl fun b _ => piece_swap i j l a b d e ha) (E e d).symm),
   fun d e hd he => (E d e).trans (Eq.trans (refl_sum fun a ha => refl_sum fun b hb =>
     piece_reflect i j l a b d e k hk ha hb hd he) (E (k-d) (k-e)).symm)⟩

theorem square_sum {α : Type} {k : ℕ} {s : Finset α} {f : α → Q}
    (h : ∀ a ∈ s, Square k (f a)) : Square k (∑ a ∈ s, f a) :=
  ⟨fun d e ho => (cell_sum _ _ _ _).trans
      (Finset.sum_eq_zero fun a ha => (h a ha).outside d e ho),
   fun d e => (cell_sum _ _ _ _).trans
      ((Finset.sum_congr rfl fun a ha => (h a ha).swap d e).trans (cell_sum _ _ _ _).symm),
   fun d e hd he => (cell_sum _ _ _ _).trans
      ((Finset.sum_congr rfl fun a ha => (h a ha).reflect d e hd he).trans
        (cell_sum _ _ _ _).symm)⟩

theorem square_scale {k : ℕ} {F : Q} (h : Square k F) (r : ℚ) :
    Square k (MvPolynomial.C r * F) :=
  ⟨fun d e ho => by simp [cell_scale, h.outside d e ho],
   fun d e => by simp only [cell_scale, h.swap d e],
   fun d e hd he => by simp only [cell_scale, h.reflect d e hd he]⟩

theorem expansion_square (k : ℕ) (f : ℕ → ℕ → ℚ) : Square k (ratExpansion k f) :=
  square_sum fun i _ => square_sum fun j _ =>
    if h : 2*i+j ≤ k then
      have e : Square k (p^i * y^j * z^(k-2*i-j)) := product_square (by omega)
      by simpa [h, lift_basis] using square_scale e (f i j)
    else
      have e : Square k 0 :=
        ⟨fun _ _ _ => by simp [cell], fun _ _ => by simp [cell], fun _ _ _ _ => by simp [cell]⟩
      by simpa [h] using e

theorem square_ext {k : ℕ} {F G : Q} (hF : Square k F) (hG : Square k G)
    (h : ∀ i j, 2*i+j ≤ k → probeQ i j F = probeQ i j G) : F = G :=
  have sorted (d e : ℕ) (hle : d ≤ e) (hs : d+e ≤ k) : cell d e F = cell d e G :=
    by simpa only [probeQ, cell, Nat.add_sub_of_le hle] using h d (e-d) (by omega)
  have below (d e : ℕ) (hs : d+e ≤ k) : cell d e F = cell d e G :=
    if hde : d ≤ e then sorted d e hde hs else
      (hF.swap d e).trans ((sorted e d (by omega) (by omega)).trans (hG.swap d e).symm)
  cells_ext fun d e =>
    if ho : k < d ∨ k < e then (hF.outside d e ho).trans (hG.outside d e ho).symm
    else if hs : d+e ≤ k then below d e hs
    else
      have hd : d ≤ k := by omega
      have he : e ≤ k := by omega
      (hF.reflect d e hd he).trans ((below (k-d) (k-e) (by omega)).trans
        (hG.reflect d e hd he).symm)

theorem fullQ {k : ℕ} {F : Q} (h : Square k F) :
    F = ratExpansion k (solve (lower k) (fun i j => probeQ i j F)) :=
  square_ext h (expansion_square _ _) fun i j hij => (eliminateQ k (fun a b => probeQ a b F) i j hij).symm

theorem fullZ {k : ℕ} {F : Q} (h : Square k F) (D : ℕ → ℕ → ℤ)
    (hd : ∀ i j, 2*i+j ≤ k → probeQ i j F = (D i j : ℚ)) :
    F = ratExpansion k (castZ (solve (lowerZ k) D)) :=
  square_ext h (expansion_square _ _) fun i j hij =>
    (hd i j hij).trans (eliminateZ k D i j hij).symm

#print axioms expansion_square
#print axioms square_ext
#print axioms fullQ
#print axioms fullZ
end
end SimpleTwoSided.G21
