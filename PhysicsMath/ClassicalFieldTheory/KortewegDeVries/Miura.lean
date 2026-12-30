module

public import PhysicsMath.ClassicalFieldTheory.KortewegDeVries.ConservationLaws
public import PhysicsMath.Mathematics.GardnerRecursion

/-!
# Miura's transformation and the infinitely many conservation laws

If `v` solves the modified equation `v_t - 6 v² v_x + v_xxx = 0`, then `u = -(v_x + v²)` solves the
equation of Korteweg and de Vries (Miura). A variant of this transformation with a small parameter
gives **infinitely many conservation laws** (Miura, Gardner and Kruskal): the densities

`w₀ = u`, `w₁ = -u_x`, `w_n = -(w_{n-1})_x + ∑_{i+j=n-2} w_i w_j`

obey `(w_n)_t + (j_n)_x = 0` with
`j_n = 3 ∑_{i+j=n} w_i w_j - 2 ∑_{i+j+k=n-2} w_i w_j w_k + (w_n)_xx` for every smooth solution.
The algebra is in `Mathematics.GardnerRecursion`. All statements are exact.

## Main results
- `isKdVSolution_miura`
- `kdv_conservation_laws`: the conservation laws of all orders
- `kdv_densities_zero`, `..._one`, `..._two`: the first densities are `u`, `-u_x`, `u_xx + u²`

## Not covered
That the densities of even order are not trivial, and that the conserved quantities are in
involution.

## References
- R. M. Miura, *Korteweg-de Vries Equation and Generalizations. I. A Remarkable Explicit Nonlinear
  Transformation*, J. Math. Phys. **9**, 1202 (1968)
- R. M. Miura, C. S. Gardner, M. D. Kruskal, *Korteweg-de Vries Equation and Generalizations. II.
  Existence of Conservation Laws and Constants of Motion*, J. Math. Phys. **9**, 1204 (1968)
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalFieldTheory.KortewegDeVries

/-- **Miura's transformation**: if `v` solves `v_t - 6 v² v_x + v_xxx = 0`, then `-(v_x + v²)`
solves the equation of Korteweg and de Vries. -/
theorem isKdVSolution_miura (v : smoothPlane)
    (hv : dT v - 6 * v ^ 2 * dX v + dX (dX (dX v)) = 0) :
    IsKdVSolution (-(dX v + v ^ 2) : smoothPlane) := by
  have six : ∀ D : Derivation ℝ smoothPlane smoothPlane, D 6 = 0 := fun D => D.map_natCast 6
  rw [isKdVSolution_iff_smooth]
  have h := congrArg dX hv
  simp only [map_add, map_sub, map_zero, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, six, mul_zero, add_zero] at h
  simp only [map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
    nsmul_eq_mul, Derivation.map_natCast, mul_zero, add_zero, dX_dT_comm]
  push_cast at h ⊢
  linear_combination -h - (2 * v) * hv

/-- **The conservation laws of all orders**: for every smooth solution and every `n` the density
`w_n` of Gardner's recursion and its flux `j_n` satisfy `(w_n)_t + (j_n)_x = 0`. -/
theorem kdv_conservation_laws (u : smoothPlane) (h : IsKdVSolution u) (n : ℕ) :
    dT (gardnerDensity dX u n) + dX (gardnerFlux dX u n) = 0 :=
  gardnerDensity_conserved dX_dT_comm ((isKdVSolution_iff_smooth u).1 h) n

/-- The density of order zero is `u`. -/
theorem kdv_densities_zero (u : smoothPlane) : gardnerDensity dX u 0 = u := by
  rw [gardnerDensity]

/-- The density of order one is `-u_x`, a total derivative. -/
theorem kdv_densities_one (u : smoothPlane) : gardnerDensity dX u 1 = -dX u := by
  rw [gardnerDensity]

/-- The density of order two is `u_xx + u²`: its integral is that of `u²`. -/
theorem kdv_densities_two (u : smoothPlane) : gardnerDensity dX u 2 = dX (dX u) + u ^ 2 := by
  rw [gardnerDensity, kdv_densities_one]
  simp [kdv_densities_zero, pow_two]

end PhysicsMath.ClassicalFieldTheory.KortewegDeVries
