import Absorption

namespace SimpleTwoSided.Formal
noncomputable section
open PowerSeries GP

theorem gp_A : GP 0 A := by
  have he : A = 1 + C z*X + C p*X^2 := by
    rw [A,z,map_add,map_one]; ring
  rw [he]
  exact (GP.one.add (cz.mul x)).add (cp.mul (x.pow 2))

theorem gp_loss : GP 0 loss :=
  (((four.mul cp).mul (x.pow 2)).add (((two.mul cp).mul cz).mul (x.pow 3))).add
    ((cp.pow 2).mul (x.pow 4))

theorem gp_base0 : GP 1 base0 :=
  (cy.add ((four.mul cp).mul x)).add ((cp.mul cz).mul (x.pow 2))
theorem gp_base1 : GP 1 base1 :=
  (cz.add ((four.mul cp).mul x)).add ((cp.mul cz).mul (x.pow 2))

theorem gp_k1 : GP 2 k1 := (cy.mul cz).add (four.mul cp)
theorem gp_k2 : GP 1 k2 := two.mul (cz.add cy)
theorem gp_tail : GP 0 (2*C p*C z*X^3+C p^2*X^4) :=
  (((two.mul cp).mul cz).mul (x.pow 3)).add ((cp.pow 2).mul (x.pow 4))

theorem gp_rem1 : GP 2 rem1 := by
  have a := ((four.mul cp).mul (cy.add cz)).mul x
  have b := ((two.mul cp).mul (cz.pow 2)).add (((five.mul cp).mul cy).mul cz)
  exact (a.add ((b.add (twelve.mul (cp.pow 2))).mul (x.pow 2))).add (gp_k1.mul gp_tail)

theorem gp_rem2 : GP 1 rem2 := by
  have a := (two.mul ((four.mul cp).add (cy.mul cz))).mul x
  have b := ((ten.mul cp).mul cz).add (cy.mul (cz.pow 2))
  exact (a.add ((b.add ((six.mul cp).mul cy)).mul (x.pow 2))).add (gp_k2.mul gp_tail)

theorem gp_Y : GP (-1) Y :=
  (cp.mul (x.pow 2)).mul ((gp_k1.mul gp_jp).add (gp_k2.mul gp_jt))

theorem gp_pay : GP (-1) pay :=
  (cp.mul (x.pow 2)).mul ((gp_rem1.mul gp_jp).add (gp_rem2.mul gp_jt))

theorem gp_sq : GP (-3) sq :=
  (((cp.mul (cz.add cy)).mul (gp_jp.pow 2)).add ((gp_k1.mul gp_jp).mul gp_jt)).add
    ((cz.add cy).mul (gp_jt.pow 2))

theorem gp_rhs {f g b : PS} (hf : GP (-1) f) (hg : GP (-1) g) (hb : GP (-1) b) :
    GP (-1) (rhs f g b) := by
  have h := (gp_loss.mul hf).add (((gp_A.pow 2).mul hg.deriv).mul hb)
  have h' := (h.add ((cp.mul (x.pow 4)).mul gp_base0)).add
    (((cp.mul (x.pow 4)).mul gp_base1).mul hg.deriv)
  exact (h'.add gp_pay).add ((cp.mul (gp_A.pow 2)).mul gp_sq)

end
end SimpleTwoSided.Formal
