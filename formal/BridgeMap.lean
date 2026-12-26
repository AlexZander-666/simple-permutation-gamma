import Common

namespace SimpleTwoSided.Bridge
noncomputable section

theorem lift_basis (n i j : ℕ) :
    liftP (basis n i j) = p^i*y^j*z^(n-1-2*i-j) := by
  simp only [basis, map_mul, map_pow, map_add, map_one, liftP, s, t,
    MvPolynomial.map_X, p, y, z, u, v]

theorem lift_expansion (n : ℕ) (g : ℕ → ℕ → ℕ) :
    liftP (expansion n g) = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n,
      if 2*i+j ≤ n-1 then (g i j : Q)*(p^i*y^j*z^(n-1-2*i-j)) else 0 := by
  simp only [expansion, map_sum, apply_ite liftP, map_zero, map_mul, map_natCast, lift_basis]

theorem lift_injective : Function.Injective liftP := by
  exact MvPolynomial.map_injective _ (fun a b h => Nat.cast_injective (R := ℚ) h)

end
end SimpleTwoSided.Bridge
