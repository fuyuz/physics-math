module

public import PhysicsMath.Mathematics.EuclideanCross
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The vector product with a fixed vector as a linear map

## Main definitions
- `crossRight b`: the continuous linear map `a ↦ a × b`

## Main results
- `inner_cross_self`: `a × b` is orthogonal to `a`
-/

@[expose] public section

open Matrix
open scoped RealInnerProductSpace

namespace PhysicsMath.Mathematics

/-- The vector product `a × b` is orthogonal to `a`. -/
theorem inner_cross_self (a b : EuclideanSpace ℝ (Fin 3)) : ⟪a, cross a b⟫ = 0 := by
  rw [cross, PiLp.inner_apply]
  have h := dot_self_cross a.ofLp b.ofLp
  simp only [dotProduct] at h
  simpa only [RCLike.inner_apply, conj_trivial, mul_comm] using h

/-- The vector product with `b`, as a linear map. -/
noncomputable def crossRight (b : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a => cross a b
      map_add' := fun a a' => by
        simp only [cross, WithLp.ofLp_add, map_add, LinearMap.add_apply, WithLp.toLp_add]
      map_smul' := fun c a => by
        simp only [cross, WithLp.ofLp_smul, map_smul, LinearMap.smul_apply, WithLp.toLp_smul,
          RingHom.id_apply] }

@[simp]
theorem crossRight_apply (a b : EuclideanSpace ℝ (Fin 3)) : crossRight b a = cross a b := rfl

end PhysicsMath.Mathematics
