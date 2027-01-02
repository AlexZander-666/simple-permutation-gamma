import BridgeJet

namespace SimpleTwoSided.Bridge
noncomputable section
open Cert Formal

theorem W_ne : W p y z ≠ 0 := by
  let e : Q →+* ℚ := MvPolynomial.eval fun _ => (1 : ℚ)
  intro he
  have h := congrArg e he
  simp only [W, p, y, z, u, v, e, map_mul, map_add, map_one, map_zero,
    MvPolynomial.eval_X] at h
  norm_num at h

theorem D_eq : D = z-y := by
  unfold D z y p
  ring

theorem op_scaled (n i j l : ℕ) :
    (W p y z)^2 * (((n:Q)+1)*linear n (p^i*y^j*z^l)) =
    L p y z i j l n * (p^i*y^j*z^l) := by
  let f := p^i*y^j*z^l
  let a := Up p y z (i:Q) l
  let b := Vy p z (j:Q)
  have hu : W p y z * du f = (v*a+b)*f := scaled_first 0 v dp_u dy_u dz_u i j l
  have hv : W p y z * dv f = (u*a+b)*f := scaled_first 1 u dp_v dy_v dz_v i j l
  have h1 : W p y z * ((1-u)*du f+(1-v)*dv f) = ((y-2*p)*a+(2-y)*b)*f := by
    rw [show (y-2*p)*a+(2-y)*b = (1-u)*(v*a+b)+(1-v)*(u*a+b) by unfold p y; ring]
    linear_combination (1-u)*hu + (1-v)*hv
  have h2 : W p y z * (u*du f+v*dv f) = (2*p*a+y*b)*f := by
    rw [show 2*p*a+y*b = u*(v*a+b)+v*(u*a+b) by unfold p y; ring]
    linear_combination u*hu + v*hv
  have h3 : (W p y z)^2*du (dv f) = cross p y z i j l * f := scaled_mixed i j l
  rw [linear_scale,D_eq]
  unfold moment L
  change (W p y z)^2 * (((n:Q)+1)*((((n:Q)-2)*p-1)*f +
    p*((1-u)*du f+(1-v)*dv f))+(z-y)*(u*du f+v*dv f+p*du (dv f))) =
    (((n:Q)+1)*((((n:Q)-2)*p-1)*(W p y z)^2+p*W p y z*((y-2*p)*a+(2-y)*b)) +
    (z-y)*(W p y z*(2*p*a+y*b)+p*cross p y z i j l))*f
  linear_combination ((n:Q)+1)*p*W p y z*h1 + (z-y)*W p y z*h2 + (z-y)*p*h3

theorem op_to_T (n i j l : ℕ) (hn : n = 1+2*i+j+l) :
    (W p y z)^2 * (((n:Q)+1)*linear n (p^i*y^j*z^l)) =
    T p y z i j l n * (p^i*y^j*z^l) := by
  rw [op_scaled]
  have e : (n:Q) = 1+2*(i:Q)+j+l := by rw [hn]; push_cast; rfl
  rw [e]
  exact congrArg (· * (p^i*y^j*z^l)) (Cert.identity p y i j l)

end
end SimpleTwoSided.Bridge
