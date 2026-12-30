import RegularCorrection

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries
def Z := S - B S
def J := geom 1^2 + C p*geom p^2
def J0 := geom 1^2 + C v*geom p^2
def J1 := geom 1^2 + C u*geom p^2
def base0 : PS := C y + 4*C p*X + C p*C z*X^2
def base1 : PS := C z + 4*C p*X + C p*C z*X^2
def mix (a b : PS) : PS :=
  (1+C p*X)^2*(a+b)+(1+X)^2*(C u*a+C v*b)

theorem geom_one : (1+(X:PS))*geom 1 = 1 := by simpa using geom_mul 1

theorem AA : A^2*geom 1^2 = (1+C p*X)^2 := by
  rw [← mul_pow, A, mul_right_comm, geom_one, one_mul]

theorem AB : A^2*geom p^2 = (1+X)^2 := by
  rw [← mul_pow, A, mul_assoc, geom_mul, mul_one]

theorem AAB : A^2*(geom 1^2*geom p^2) = 1 := by
  rw [← mul_assoc, AA, ← mul_pow, geom_mul, one_pow]

theorem A_J : A^2*J = base1 := by
  rw [J, mul_add, mul_left_comm (A^2) (C p), AA, AB, base1, z, map_add, map_one]
  exact Kernel.derivative_weight _ _

theorem A_initial : A^2*(J0*J1-J*dx R) = base0 := by
  have hp : C p = C u * C v := map_mul C _ _
  rw [J0,J1,J,dx_R, hp, Kernel.constant_cancel]
  have h : A^2 * (geom 1^2 + C u*C v*geom p^2) = base1 := by
    simpa only [J, p, map_mul] using A_J
  rw [mul_sub, h]
  have he : A^2*((1-C u)*(1-C v)*geom 1^2*geom p^2) = (1-C u)*(1-C v) := by
    rw [mul_assoc ((1-C u)*(1-C v)), mul_left_comm, AAB, mul_one]
  rw [he]
  simp only [base1, base0, y, z, p, map_mul, map_add, map_one]
  ring

theorem A_cross (a b : PS) : A^2*(J1*a+J0*b) = mix a b := by
  rw [mix, ← AA, ← AB, J0, J1]
  ring

theorem L_sub (i : Fin 2) (q : Q) (a b : PS) :
    L i q (a-b) = L i q a - L i q b := by
  simp only [L, M, map_sub]
  ring

theorem after_inverse (hb : BlockGoal) :
    (-X^4*C p*J - Z)*(dx R - dx S)
    + C p*((-X^2*J0 - L 0 u S)*(-X^2*J1 - L 1 v S)) = 0 := by
  have h := inverse_equation
  rw [H_eq hb, B_sub, map_sub, L_sub, L_sub, L_R0, L_R1] at h
  have hc : R - S - X - (B R - B S) = -X^4*C p*J - Z := by
    unfold J Z
    linear_combination correction
  rw [hc] at h
  exact h

theorem reduced (hb : BlockGoal) :
    den*Z =
      (A^2*dx S)*Z +
      C p*X^4 * base0 + C p*X^4 * base1 * dx S +
      C p*X^2*mix (L 0 u S) (L 1 v S) +
      C p*A^2*(L 0 u S*L 1 v S) := by
  rw [← A_dx_R, ← A_initial, ← A_J, ← A_cross]
  linear_combination -A^2*after_inverse hb

end
end SimpleTwoSided.Formal
