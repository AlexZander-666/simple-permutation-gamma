import Euler
namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

def W := comp H_zero (dx F)
theorem Wr : W * dx H = 1 := by rw [W, ← dx_comp, FH, derivative_X]

theorem deriv_recip {K : Type*} [CommRing K] (w r a b : K)
    (hr : w*r=1) (h : a*r+w*b=0) : a = -w^2*b := by
  calc
    a = a*(w*r) := by rw [hr, mul_one]
    _ = w*(a*r+w*b) - w^2*b := by ring
    _ = -w^2*b := by rw [h, mul_zero, zero_sub, neg_mul]

theorem dxW : dx W = -W^2*dx (dx H) := by
  apply deriv_recip W _ _ _ Wr
  rw [← dx_mul, Wr, derivative_one]

theorem diW (i : Fin 2) : d i W = -W^2*dx (d i H) := by
  rw [← d_dx]
  apply deriv_recip W _ _ _ Wr
  rw [← d_mul, Wr, d_one]

theorem comp_deriv (f : PS) : comp H_zero (dx f) = dx (comp H_zero f)*W := by
  rw [dx_comp, mul_assoc, mul_comm (dx H) W, Wr, mul_one]

theorem jet_first (i : Fin 2) : comp H_zero (d i F) = -W * d i H := by
  have h := d_comp i H_zero F
  rw [FH, d_X] at h
  exact (eq_neg_of_add_eq_zero_left h.symm).trans (neg_mul _ _).symm

theorem jet_size : comp H_zero (dx (dx F)) = -W^2*dx (dx H)*W := by
  rw [comp_deriv (dx F), ← dxW]
  rfl

theorem jet_cross (i : Fin 2) :
    comp H_zero (dx (d i F)) = (W^2*dx (dx H)*d i H - W*dx (d i H))*W := by
  rw [comp_deriv, jet_first, dx_mul, map_neg, dxW]
  ring

theorem jet_mixed :
    comp H_zero (d 0 (d 1 F)) =
    W^2*dx (d 0 H)*d 1 H - W*d 0 (d 1 H)
      -(W^2*dx (dx H)*d 1 H - W*dx (d 1 H))*W*d 0 H := by
  rw [← sub_eq_iff_eq_add.mpr (d_comp 0 H_zero (d 1 F))]
  rw [jet_first, d_mul, map_neg, diW, jet_cross]
  ring

def M (i : Fin 2) (q : Q) (f : PS) := (1-C q)*d i f - f
def L (i : Fin 2) (q : Q) (f : PS) := X*dx f + M i q f
def mom (f : PS) := C u*d 0 f + C v*d 1 f + C p*d 0 (d 1 f)

theorem jet_algebra {K : Type*} [CommRing K] (s t x h r w b a c j k m : K)
    (hr : w*r=1)
    (he : w = 1+x+(1+2*(s*t))*h*w + (s*t)*h^2*(-w^2*b*w)
     + s*(1-s)*(-w*a) + t*(1-t)*(-w*c)
     + (s*t)*h*((1-s)*((w^2*b*a-w*j)*w)+(1-t)*((w^2*b*c-w*k)*w))
     + (s*t)*((1-s)*(1-t))*(w^2*j*c-w*m-(w^2*b*c-w*k)*w*a)) :
    1 = r*(1+x)+h - ((1-s)*(1-t))*(s*a+t*c+(s*t)*m)
      + (s*t)*(((1-s)*j-r)*((1-t)*c-h)+((1-s)*a-h)*((1-t)*k-r))*w
      + (s*t)*(((1-s)*a-h)*((1-t)*c-h))*(-w^2*b) := by
  let G := (1+2*(s*t))*h - (s*t)*h^2*(w^2*b)
     - s*(1-s)*a - t*(1-t)*c
     + (s*t)*h*((1-s)*(w^2*b*a-w*j)+(1-t)*(w^2*b*c-w*k))
     + (s*t)*((1-s)*(1-t))*(w*j*c-m-(w^2*b*c-w*k)*a)
  have he' : w = 1+x+G*w := by
    refine he.trans ?_
    dsimp only [G]
    ring
  calc
    1 = w*r := hr.symm
    _ = (1+x+G*w)*r := congrArg (· * r) he'
    _ = r*(1+x)+G := by rw [add_mul, mul_assoc G, hr, mul_one, mul_comm (1+x)]
    _ = _ := by
      dsimp only [G]
      linear_combination s*t*((1-t)*c-h+(1-s)*a-h)*hr

theorem inverse_pde (hg : GridGoal) :
    1 = dx ((1+X)*H) - C D*mom H + dx (C p * (M 0 u H * M 1 v H) * W) := by
  have he := congrArg (comp H_zero) (grid_pde hg)
  simp only [map_add, map_mul, map_sub, map_one, map_ofNat, map_pow, comp_X,
    comp_C, FH, jet_size, jet_cross, jet_mixed, jet_first] at he
  have h := jet_algebra (C u) (C v) X H (dx H) W (dx (dx H))
    (d 0 H) (d 1 H) (dx (d 0 H)) (dx (d 1 H)) (d 0 (d 1 H)) Wr
  simp only [p, D, map_mul, map_sub, map_one] at he
  specialize h he
  refine h.trans ?_
  simp only [dx_mul, M, mom, p, D, map_mul, map_sub, map_add, map_one,
    derivative_one, derivative_C, derivative_X, dxW]
  ring

end
end SimpleTwoSided.Formal
