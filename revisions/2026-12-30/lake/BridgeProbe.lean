import BridgeMap
import Basis

namespace SimpleTwoSided.Bridge
noncomputable section
open Polynomial

abbrev BQ := Polynomial (Polynomial ℚ)
def evQ : Q →+* BQ :=
  MvPolynomial.eval₂Hom (C.comp C) (fun i : Fin 2 => if i=0 then X else C X)

theorem evQ_eq :
    evQ.comp liftP =
      (mapRingHom (mapRingHom (Nat.castRingHom ℚ))).comp Basis.ev := by
  apply MvPolynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, liftP, MvPolynomial.map_C, evQ, Basis.ev,
      MvPolynomial.eval₂Hom_C]
    change C (C (r : ℚ)) = (mapRingHom (mapRingHom (Nat.castRingHom ℚ))) (r : Basis.B)
    simp only [map_natCast]
  · intro i
    simp only [RingHom.comp_apply, liftP, MvPolynomial.map_X, evQ, Basis.ev,
      MvPolynomial.eval₂Hom_X', coe_mapRingHom]
    split <;> simp [coe_mapRingHom]

def probeQ (i j : ℕ) (f : Q) : ℚ := ((evQ f).coeff i).coeff (i+j)

theorem probeQ_lift (i j : ℕ) (f : P) :
    probeQ i j (liftP f) = (Basis.probe i j f : ℚ) := by
  unfold probeQ Basis.probe
  rw [← RingHom.comp_apply,evQ_eq,RingHom.comp_apply,coe_mapRingHom,coeff_map,
    coe_mapRingHom,coeff_map]
  rfl

theorem probeQ_scale (i j : ℕ) (r : ℚ) (f : P) :
    probeQ i j (MvPolynomial.C r * liftP f) = r * (Basis.probe i j f : ℚ) := by
  rw [← probeQ_lift]
  unfold probeQ
  rw [map_mul,evQ,MvPolynomial.eval₂Hom_C,RingHom.comp_apply,coeff_C_mul,coeff_C_mul]

theorem probeQ_sum (i j : ℕ) (s : Finset ℕ) (f : ℕ → Q) :
    probeQ i j (∑ a ∈ s, f a) = ∑ a ∈ s, probeQ i j (f a) := by
  simp only [probeQ, map_sum, Polynomial.finsetSum_coeff]

end
end SimpleTwoSided.Bridge
