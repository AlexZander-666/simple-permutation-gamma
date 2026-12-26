import Components

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries

def loss : PS := 4*C p*X^2 + 2*C p*C z*X^3 + C p^2*X^4
def k1 : PS := C y*C z+4*C p
def k2 : PS := 2*(C z+C y)
def rem1 : PS :=
  4*C p*(C y+C z)*X+(2*C p*C z^2+5*C p*C y*C z+12*C p^2)*X^2
    +k1*(2*C p*C z*X^3+C p^2*X^4)
def rem2 : PS :=
  2*(4*C p+C y*C z)*X+(10*C p*C z+C y*C z^2+6*C p*C y)*X^2
    +k2*(2*C p*C z*X^3+C p^2*X^4)

def Y : PS := C p*X^2*(k1*jp+k2*jt)
def pay : PS := C p*X^2*(rem1*jp+rem2*jt)
def sq : PS := C p*(C z+C y)*jp^2+(C y*C z+4*C p)*jp*jt+(C z+C y)*jt^2
def U := Z - Y

theorem den_loss : den = 1-loss := by unfold den loss; ring

theorem mix_pay : C p*X^2*mix lu lv = den*Y + pay := by
  let a := C y*C z+4*C p+4*C p*(C y+C z)*X+C p*(2*C z^2+C y*C z-4*C p)*X^2
  let b := 2*(C z+C y)+2*(4*C p+C y*C z)*X+(2*C p*C z+C y*C z^2-2*C p*C y)*X^2
  have h : mix lu lv = a*jp + b*jt := by
    simpa only [a,b,mix,lu,lv,z,y,p,map_add,map_one,map_mul] using
      (Kernel.mixed (C u) (C v) X jp jt)
  have ha : a-k1*den = rem1 := Kernel.absorb_one (C p) (C y) (C z) X
  have hb : b-k2*den = rem2 := Kernel.absorb_two (C p) (C y) (C z) X
  rw [h, Y, pay, ← ha, ← hb]
  ring

theorem square_pay : lu * lv = sq := by
  simpa only [lu,lv,sq,z,y,p,map_add,map_one,map_mul] using
    (Kernel.square (C u) (C v) jp jt)

def rhs (f g b : PS) : PS :=
  loss*f + (A^2*dx g)*b +
  C p*X^4*base0 + C p*X^4*base1*dx g +
  pay + C p*A^2*sq

theorem approx_rhs {n : ℕ} (hs : ∀ m < n, Pos (m-1) (small m)) :
    Agree (n+1) U (rhs U S Z) := by
  obtain ⟨ha,hb⟩ := component_match hs
  have h :
      Agree (n+1) (den*Z)
        ((A^2*dx S)*Z+C p*X^4*base0+C p*X^4*base1*dx S+
         C p*X^2*mix lu lv+C p*A^2*(lu*lv)) := by
    rw [reduced Blocks.main]
    exact ((Agree.refl _ _).add (approx_mix ha hb)).add (approx_square ha hb)
  rw [mix_pay, square_pay] at h
  have h' := (h.sub (Agree.refl _ (den*Y))).add (Agree.refl _ (loss*U))
  have hleft : den*Z-den*Y+loss*U = U := by rw [den_loss,U]; ring
  rw [hleft] at h'
  refine h'.trans ?_
  have heq :
      (A^2*dx S)*Z+C p*X^4*base0+C p*X^4*base1*dx S+
      (den*Y+pay)+C p*A^2*sq-den*Y+loss*U = rhs U S Z := by
    unfold rhs
    ring
  rw [heq]
  exact Agree.refl _ _

theorem loss_start : Starts 1 loss := by
  apply Starts.of_zero
  simp [loss]

theorem rhs_cut (n : ℕ) :
    Agree (n+1) (rhs U S Z) (rhs (cut n U) (cut n S) (cut n Z)) := by
  have hu := (Agree.cut_eq n U).delayLeft loss_start
  have hd := (Agree.cut_eq n S).deriv
  have h1 : Agree (n+1) ((A^2*dx S)*Z) ((A^2*dx (cut n S))*(cut n Z)) := by
    have hZ : Starts 2 Z := starts_Z.mono (by decide)
    have hL : Starts 1 (A^2 * dx (cut n S)) :=
      (((starts_S.cut_eq n).deriv.mono (by decide : 1 ≤ 4-1))).left _
    exact (((hd.left (A^2)).delay hZ).mono (by omega)).trans ((Agree.cut_eq n Z).delayLeft hL)
  have h2 : Agree (n+1) (C p*X^4*base1*dx S) (C p*X^4*base1*dx (cut n S)) :=
    (hd.delayLeft (((Starts.xpow 4).left (C p)).mul base1)).mono (by omega)
  exact (((((hu.add h1).add (Agree.refl _ _)).add h2).add (Agree.refl _ _)).add (Agree.refl _ _))

end
end SimpleTwoSided.Formal
