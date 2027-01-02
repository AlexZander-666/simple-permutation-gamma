import BridgeAlgebra
import LinearDef
import Mathlib.Tactic.LinearCombination

namespace SimpleTwoSided.Bridge
noncomputable section
open MvPolynomial Cert

theorem dp_u : pderiv 0 p = v := by
  rw [p,pderiv_mul, u,v,pderiv_X_self,pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp

theorem dp_v : pderiv 1 p = u := by
  rw [p,pderiv_mul, u,v,pderiv_X_self,pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp

theorem dy_u : pderiv 0 y = 1 := by
  rw [y,map_add, u,v,pderiv_X_self,pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0),add_zero]

theorem dy_v : pderiv 1 y = 1 := by
  rw [y,map_add, u,v,pderiv_X_self,pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1),zero_add]

theorem dz_u : pderiv 0 z = v := by rw [z,map_add,pderiv_one,dp_u,zero_add]
theorem dz_v : pderiv 1 z = u := by rw [z,map_add,pderiv_one,dp_v,zero_add]

theorem dp_nat (a : Fin 2) (m : ℕ) : pderiv a (m : Q) = 0 := by
  simpa only [map_natCast] using (pderiv_C (i := a) (a := (m : ℚ)))

theorem scaled_pow (a : Fin 2) (q : Q) (m : ℕ) :
    q * pderiv a (q^m) = m * pderiv a q * q^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [pderiv_pow,Nat.add_sub_cancel,pow_succ]
    ring

theorem scaled_first (a : Fin 2) (x : Q) (hp : pderiv a p = x)
    (hy : pderiv a y = 1) (hz : pderiv a z = x) (i j l : ℕ) :
    W p y z * pderiv a (p^i*y^j*z^l) =
      first p y z i j l x * (p^i*y^j*z^l) := by
  have h1 := scaled_pow a p i
  have h2 := scaled_pow a y j
  have h3 := scaled_pow a z l
  rw [hp] at h1
  rw [hy] at h2
  rw [hz] at h3
  rw [pderiv_mul, pderiv_mul]
  unfold W first Up Vy
  linear_combination y*z*y^j*z^l*h1 + p*z*p^i*z^l*h2 + p*y*p^i*y^j*h3

theorem dW_eq : pderiv 0 (W p y z) = dW p y z v := by
  simp only [W,dW,pderiv_mul,dp_u,dy_u,dz_u]
  ring

theorem dFirst_eq (i j l : ℕ) :
    pderiv 0 (first p y z i j l u) = dFirst u v p y z i j l := by
  have hu : pderiv 0 u = 1 := pderiv_X_self _
  simp only [first,dFirst,Up,Vy,pderiv_mul,dp_u,dy_u,dz_u,map_add,dp_nat,hu]
  ring

theorem scaled_mixed (i j l : ℕ) :
    (W p y z)^2 * du (dv (p^i*y^j*z^l)) =
    cross p y z i j l * (p^i*y^j*z^l) := by
  have hu := scaled_first 0 v dp_u dy_u dz_u i j l
  have hv := scaled_first 1 u dp_v dy_v dz_v i j l
  have hd := congrArg (pderiv (R := ℚ) (0 : Fin 2)) hv
  rw [pderiv_mul,pderiv_mul (f := first p y z i j l u),dW_eq,dFirst_eq] at hd
  have hm : W p y z * dFirst u v p y z i j l +
      (first p y z i j l v - dW p y z v)*first p y z i j l u =
      cross p y z i j l := Cert.mixed u v z i j l
  rw [← hm,du,dv]
  linear_combination W p y z * hd + first p y z i j l u * hu - dW p y z v * hv

end
end SimpleTwoSided.Bridge
