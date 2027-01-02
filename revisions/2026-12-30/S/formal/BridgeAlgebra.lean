import Mathlib.Tactic.Ring

/- Polynomial certificate for (12). W clears the three formal denominators.
   Up, Vy are W times the logarithmic first derivatives. -/
namespace SimpleTwoSided.Bridge.Cert
section
variable {R : Type*} [CommRing R]

def W (p y z : R) := p*y*z
def Up (p y z i l : R) := (i*z+l*p)*y
def Vy (p z j : R) := j*p*z
def Upp (p y z i l : R) := (i*(i-1)*z^2 + 2*i*l*p*z + l*(l-1)*p^2)*y^2
def Vyy (p z j : R) := j*(j-1)*(p*z)^2
def first (p y z i j l x : R) := x*Up p y z i l + Vy p z j
def dW (p y z v : R) := v*y*z+p*z+p*y*v
def dFirst (u v p y z i j l : R) :=
  Up p y z i l + u*((i*v+l*v)*y+(i*z+l*p)) + j*v*z+j*p*v
def cross (p y z i j l : R) :=
  W p y z * Up p y z i l + p*Upp p y z i l +
    y*Up p y z i l*Vy p z j + Vyy p z j

def L (p y z i j l n : R) :=
  (n+1)*(((n-2)*p-1)*(W p y z)^2 +
    p*W p y z*((y-2*p)*Up p y z i l + (2-y)*Vy p z j)) +
    (z-y)*(W p y z*(2*p*Up p y z i l+y*Vy p z j) + p*cross p y z i j l)

def T (p y z i j l n : R) :=
  ((i+1)*(i+1+j)-n-2)*z*(W p y z)^2 + ((i+1)*(i+1+l)-n)*y*(W p y z)^2 +
  j*(j-1)*p*z*(p*z)^2 + j*(2*n+3-j)*p*(p*z)*W p y z +
  l*(l-1)*p*y*(p*y)^2 + l*(2*n+3-l)*p*(p*y)*W p y z

set_option maxHeartbeats 2000000 in
theorem mixed (u v z i j l : R) :
    let p := u*v
    let y := u+v
    W p y z * dFirst u v p y z i j l +
    (first p y z i j l v - dW p y z v)*first p y z i j l u = cross p y z i j l := by
  dsimp only [W,dFirst,first,dW,cross,Up,Vy,Upp,Vyy]
  ring

set_option maxHeartbeats 2500000 in
theorem identity (p y i j l : R) :
    let z := 1+p
    let n := 1+2*i+j+l
    L p y z i j l n = T p y z i j l n := by
  dsimp only [L,T,cross,W,Up,Vy,Upp,Vyy]
  ring

end
end SimpleTwoSided.Bridge.Cert
