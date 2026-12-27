module

public import Mathlib.LinearAlgebra.SesquilinearForm.Basic
public import PhysicsMath.SpaceTime.Minkowski.Basic

/-!
# Nondegeneracy of the Minkowski inner product

Pure algebra; nothing is assumed about nature.

## Main results
- `minkowski_single_right`: `u · e_μ = η_μμ u^μ`
- `eq_of_minkowski_eq`: a four-vector is determined by its inner products with all four-vectors
- `minkowski_nondegenerate`: the Minkowski inner product is nondegenerate

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §6
-/

@[expose] public section

namespace PhysicsMath.SpaceTime.Minkowski

/-- The diagonal entries of the metric do not vanish. -/
theorem metricSign_ne_zero (μ : Fin 4) : metricSign μ ≠ 0 := by
  fin_cases μ <;> simp [metricSign]

/-- The inner product with the basis vector `e_μ` picks out the component: `u · e_μ = η_μμ u^μ`. -/
theorem minkowski_single_right (u : FourVector) (μ : Fin 4) :
    minkowski u (Pi.single μ 1) = metricSign μ * u μ := by
  rw [minkowski_eq_sum, Finset.sum_eq_single μ]
  · rw [Pi.single_eq_same, mul_one]
  · intro ν _ hν
    rw [Pi.single_eq_of_ne hν, mul_zero]
  · exact fun h => absurd (Finset.mem_univ μ) h

/-- A four-vector is determined by its inner products with all four-vectors. -/
theorem eq_of_minkowski_eq {u v : FourVector} (h : ∀ w, minkowski u w = minkowski v w) :
    u = v := by
  funext μ
  have hμ := h (Pi.single μ 1)
  rw [minkowski_single_right, minkowski_single_right] at hμ
  exact mul_left_cancel₀ (metricSign_ne_zero μ) hμ

/-- The Minkowski inner product is nondegenerate: only the zero vector is orthogonal to every
four-vector. -/
theorem minkowski_nondegenerate : minkowski.Nondegenerate := by
  constructor
  · intro u h
    exact eq_of_minkowski_eq fun w => by rw [h w, map_zero, LinearMap.zero_apply]
  · intro u h
    exact eq_of_minkowski_eq fun w => by
      rw [minkowski_comm, h w, map_zero, LinearMap.zero_apply]

end PhysicsMath.SpaceTime.Minkowski
