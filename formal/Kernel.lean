import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Ring.Int

/- Algebraic certificates for PROOF.md. Parameters include formal derivative jets.
   No theorem here asserts that an arbitrary jet is a generating function. -/
namespace SimpleTwoSided.Kernel
set_option maxHeartbeats 1500000

section
variable {K : Type*} [CommRing K]

theorem asc_transport (i j a b : K) :
    (i+a+b+1)*(i+j-a+b+1) = (i+1)*(i+j+1)+a*(j-a)+b*(2*i+j+2)+b^2 := by
  ring

theorem desc_transport (i l a b : K) :
    (i+a+b+1)*(i+l+a-b+1) = (i+1)*(i+l+1)+b*(l-b)+a*(2*i+l+2)+a^2 := by
  ring

theorem normalizing_operator (s t n f fs ft fst : K) :
    let p := s*t
    let D := (1-s)*(1-t)
    (n+1)*(1+n*p)*f+s*(1-s)*(1+n*t)*fs+t*(1-t)*(1+n*s)*ft+p*D*fst
      -2*(n+1)*(1+p)*f =
      (n+1)*(((n-2)*p-1)*f+p*((1-s)*fs+(1-t)*ft))+D*(s*fs+t*ft+p*fst) := by
  dsimp
  ring

/-- The expanded RHS of (7) after (8), times H'^3, equals the RHS of (9)
    times H'^2. h=H, r=H', b=H'', u=H_s, v=H_t, a=H'_s, c=H'_t, d=H_st. -/
theorem inverse_jet (s t x h r b u v a c d : K) :
    let p := s*t
    let D := (1-s)*(1-t)
    let m := (1-s)*u-h
    let k := (1-t)*v-h
    (1+x)*r^3+(1+2*p)*h*r^2-p*h^2*b
      -s*(1-s)*u*r^2-t*(1-t)*v*r^2
      +p*h*((1-s)*(-a*r+b*u)+(1-t)*(-c*r+b*v))
      +p*D*(-d*r^2+(a*v+c*u)*r-u*v*b)
      =
      (h+(1+x)*r-D*(s*u+t*v+p*d))*r^2
        +p*((((1-s)*a-r)*k+m*((1-t)*c-r))*r-m*k*b) := by
  dsimp
  ring

theorem shift_product (a b x r : K) :
    (a-x*r)*(b-x*r) = a*b-x*r*(a+b)+x^2*r^2 := by ring

theorem size_linear (p n h u v : K) :
    -h+p*((n-1)*h+u+(n-1)*h+v)-p*n*h =
    ((n-2)*p-1)*h+p*(u+v) := by ring

theorem denominator (p x : K) :
    (1+p*x)^2+(1+x)^2-((1+x)*(1+p*x))^2 =
      1-4*p*x^2-2*p*(1+p)*x^3-p^2*x^4 := by ring

theorem constant_cancel (s t a b : K) :
    (a+t*b)*(a+s*b)-(a+s*t*b)*(a+b-1) =
      a+s*t*b-(1-s)*(1-t)*a*b := by ring

theorem initial (s t x : K) :
    (1+s*t*x)^2+s*t*(1+x)^2-(1-s)*(1-t) =
      (s+t)+4*(s*t)*x+(s*t)*(1+s*t)*x^2 := by ring

theorem derivative_weight (p x : K) :
    (1+p*x)^2+p*(1+x)^2 = 1+p+4*p*x+p*(1+p)*x^2 := by ring

theorem mixed (s t x P T : K) :
    let p := s*t
    let y := s+t
    let z := 1+p
    let a := t*(1+s)*P+(1+t)*T
    let b := s*(1+t)*P+(1+s)*T
    (1+p*x)^2*(a+b)+(1+x)^2*(s*a+t*b) =
       (y*z+4*p+4*p*(y+z)*x+p*(2*z^2+y*z-4*p)*x^2)*P
       +(2*(z+y)+2*(4*p+y*z)*x+(2*p*z+y*z^2-2*p*y)*x^2)*T := by
  dsimp
  ring

theorem square (s t P T : K) :
    let p := s*t
    let y := s+t
    let z := 1+p
    (t*(1+s)*P+(1+t)*T)*(s*(1+t)*P+(1+s)*T) =
      p*(z+y)*P^2+(y*z+4*p)*P*T+(z+y)*T^2 := by
  dsimp
  ring

theorem absorb_one (p y z x : K) :
    let c := 1-4*p*x^2-2*p*z*x^3-p^2*x^4
    let k := y*z+4*p
    (k+4*p*(y+z)*x+p*(2*z^2+y*z-4*p)*x^2)-k*c =
      4*p*(y+z)*x+(2*p*z^2+5*p*y*z+12*p^2)*x^2+k*(2*p*z*x^3+p^2*x^4) := by
  dsimp
  ring

theorem absorb_two (p y z x : K) :
    let c := 1-4*p*x^2-2*p*z*x^3-p^2*x^4
    let k := 2*(z+y)
    (k+2*(4*p+y*z)*x+(2*p*z+y*z^2-2*p*y)*x^2)-k*c =
      2*(4*p+y*z)*x+(10*p*z+y*z^2+6*p*y)*x^2+k*(2*p*z*x^3+p^2*x^4) := by
  dsimp
  ring
end

/-- Equation (12) divided by the basis monomial. Substitution takes place in
    the fraction field, with p,y,z nonzero as rational functions. -/
theorem basis_linear {K : Type*} [Field K] (p y i j l : K)
    (hp : p ≠ 0) (hy : y ≠ 0) (hz : 1+p ≠ 0) :
    let z := 1+p
    let n := 1+2*i+j+l
    let U := i/p+l/z
    let V := j/y
    let UU := i*(i-1)/p^2+2*i*l/(p*z)+l*(l-1)/z^2
    let VV := j*(j-1)/y^2
    (n+1)*(((n-2)*p-1)+p*((y-2*p)*U+(2-y)*V))
      +(z-y)*(3*p*U+y*V+p^2*UU+p*y*U*V+p*VV)
       =
     ((i+1)*(i+1+j)-n-2)*z+((i+1)*(i+1+l)-n)*y
      +j*(j-1)*p*z/y^2+j*(2*n+3-j)*p/y
      +l*(l-1)*p*y/z^2+l*(2*n+3-l)*p/z := by
  dsimp
  field_simp
  ring

end SimpleTwoSided.Kernel
