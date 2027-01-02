import G21Weight

/-! The entire grading table in the independent ring, with a common
interface for the signed series and its truncations. -/
namespace SimpleTwoSided.G21F
open G21 PowerSeries
noncomputable section

local notation "p₀" => var3 0
local notation "y₀" => var3 1
local notation "z₀" => var3 2

def aa : Tri := 1 + z₀*X + p₀*X^2
def cc : Tri := 1 - 4*p₀*X^2 - 2*p₀*z₀*X^3 - p₀^2*X^4
def kk₁ : Tri := y₀*z₀ + 4*p₀ + 4*p₀*(y₀+z₀)*X + p₀*(2*z₀^2+y₀*z₀-4*p₀)*X^2
def kk₂ : Tri := 2*(z₀+y₀) + 2*(4*p₀+y₀*z₀)*X + (2*p₀*z₀+y₀*z₀^2-2*p₀*y₀)*X^2
def qq (F : Tri) : Tri :=
  p₀*(z₀+y₀)*gp F^2 + (y₀*z₀+4*p₀)*gp F*gt F + (z₀+y₀)*gt F^2
def nn (F : Tri) : Tri :=
  p₀*X^4*(y₀+4*p₀*X+p₀*z₀*X^2) + p₀*X^4*(z₀+4*p₀*X+p₀*z₀*X^2)*derivative G21.T F +
  p₀*X^2*(kk₁*gp F+kk₂*gt F) + p₀*aa^2*qq F
def dd (F : Tri) : Tri := cc - aa^2*derivative G21.T F
def rr (F : Tri) : Tri := aa^2*derivative G21.T F*invOfUnit cc 1
def term (F : Tri) (q : ℕ) : Tri := nn F*invOfUnit cc 1*rr F^q
def quot3 (F : Tri) : Tri := nn F*invOfUnit (dd F) 1

open Grade
theorem grade_aa : Grade 0 aa := (one.add (grade_z.mul x)).add (grade_p.mul (x.pow 2))

theorem grade_cc : Grade 0 cc :=
  ((one.sub ((four.mul grade_p).mul (x.pow 2))).sub
    (((two.mul grade_p).mul grade_z).mul (x.pow 3))).sub ((grade_p.pow 2).mul (x.pow 4))

theorem grade_kk₁ : Grade 2 kk₁ :=
  (((grade_y.mul grade_z).add (four.mul grade_p)).add
    (((four.mul grade_p).mul (grade_y.add grade_z)).mul x)).add
    ((grade_p.mul (((two.mul (grade_z.pow 2)).add (grade_y.mul grade_z)).sub
    (four.mul grade_p))).mul (x.pow 2))

theorem grade_kk₂ : Grade 1 kk₂ :=
  ((two.mul (grade_z.add grade_y)).add
    ((two.mul ((four.mul grade_p).add (grade_y.mul grade_z))).mul x)).add
    (((((two.mul grade_p).mul grade_z).add (grade_y.mul (grade_z.pow 2))).sub
      ((two.mul grade_p).mul grade_y)).mul (x.pow 2))

variable {F : Tri}

theorem grade_qq (h : Grade (-1) F) : Grade (-3) (qq F) :=
  (((grade_p.mul (grade_z.add grade_y)).mul (h.p.pow 2)).add
    ((((grade_y.mul grade_z).add (four.mul grade_p)).mul h.p).mul h.t)).add
    ((grade_z.add grade_y).mul (h.t.pow 2))

theorem grade_nn (h : Grade (-1) F) : Grade (-1) (nn F) :=
  let b (V : Tri) (hv : Grade 1 V) : Grade (-1) (p₀*X^4*(V+4*p₀*X+p₀*z₀*X^2)) :=
    (grade_p.mul (x.pow 4)).mul
      ((hv.add ((four.mul grade_p).mul x)).add ((grade_p.mul grade_z).mul (x.pow 2)))
  (((b _ grade_y).add ((b _ grade_z).mul h.deriv)).add
    ((grade_p.mul (x.pow 2)).mul ((grade_kk₁.mul h.p).add (grade_kk₂.mul h.t)))).add
    ((grade_p.mul (grade_aa.pow 2)).mul (grade_qq h))

theorem grade_rr (h : Grade (-1) F) : Grade 0 (rr F) :=
  ((grade_aa.pow 2).mul h.deriv).mul grade_cc.inv

theorem grade_term (h : Grade (-1) F) (q : ℕ) : Grade (-1) (term F q) :=
  ((grade_nn h).mul grade_cc.inv).mul
    (show Grade 0 (rr F^q) by simpa using (grade_rr h).pow q)

theorem grade_dd (h : Grade (-1) F) : Grade 0 (dd F) :=
  grade_cc.sub ((grade_aa.pow 2).mul h.deriv)

theorem grade_quot (h : Grade (-1) F) : Grade (-1) (quot3 F) :=
  (grade_nn h).mul (grade_dd h).inv

theorem table (h : Grade (-1) F) :
    Grade 0 aa ∧ Grade 0 cc ∧ Grade 0 (invOfUnit cc 1) ∧
    Grade 0 (derivative G21.T F) ∧ Grade (-3) (gp F) ∧ Grade (-2) (gt F) ∧
    Grade 2 kk₁ ∧ Grade 1 kk₂ ∧ Grade (-3) (qq F) ∧ Grade (-1) (nn F) ∧
    Grade 0 (rr F) ∧ (∀ q, Grade (-1) (term F q)) ∧ Grade (-1) (quot3 F) :=
  ⟨grade_aa, grade_cc, grade_cc.inv, h.deriv, h.p, h.t, grade_kk₁, grade_kk₂,
    grade_qq h, grade_nn h, grade_rr h, grade_term h, grade_quot h⟩

end
end SimpleTwoSided.G21F
