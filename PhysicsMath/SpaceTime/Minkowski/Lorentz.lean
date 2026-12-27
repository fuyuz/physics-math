module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import PhysicsMath.SpaceTime.Minkowski.Nondegenerate

/-!
# The Lorentz group

The linear maps that preserve the Minkowski inner product. Pure mathematics; nothing is assumed
about nature. This is the full group `O(1, 3)`: it includes rotations, boosts, space inversion and
time reversal.

## Main definitions
- `lorentzGroup`: the subgroup of linear automorphisms preserving `minkowski`
- `lorentzGroup.ofLinearMap`: a linear map preserving `minkowski` is automatically invertible

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §4
-/

@[expose] public section

namespace PhysicsMath.SpaceTime.Minkowski

/-- The **Lorentz group** `O(1, 3)`: linear automorphisms of spacetime that preserve the Minkowski
inner product. -/
def lorentzGroup : Subgroup (FourVector ≃ₗ[ℝ] FourVector) where
  carrier := {Λ | ∀ u v, minkowski (Λ u) (Λ v) = minkowski u v}
  one_mem' _ _ := rfl
  mul_mem' {Λ Λ'} h h' u v := (h (Λ' u) (Λ' v)).trans (h' u v)
  inv_mem' {Λ} h u v := by
    have h' := h (Λ.symm u) (Λ.symm v)
    rw [Λ.apply_symm_apply, Λ.apply_symm_apply] at h'
    exact h'.symm

/-- A Lorentz transformation preserves the Minkowski inner product. -/
theorem lorentzGroup.minkowski_apply_apply (Λ : lorentzGroup) (u v : FourVector) :
    minkowski (Λ.1 u) (Λ.1 v) = minkowski u v :=
  Λ.2 u v

/-- A linear map that preserves the Minkowski inner product is injective, by nondegeneracy. -/
theorem injective_of_preserves_minkowski (L : FourVector →ₗ[ℝ] FourVector)
    (h : ∀ u v, minkowski (L u) (L v) = minkowski u v) : Function.Injective L :=
  fun u u' huu' => eq_of_minkowski_eq fun w => by rw [← h u w, ← h u' w, huu']

/-- The Lorentz transformation given by a linear map that preserves the Minkowski inner product. -/
noncomputable def lorentzGroup.ofLinearMap (L : FourVector →ₗ[ℝ] FourVector)
    (h : ∀ u v, minkowski (L u) (L v) = minkowski u v) : lorentzGroup :=
  ⟨LinearEquiv.ofInjectiveEndo L (injective_of_preserves_minkowski L h), h⟩

@[simp]
theorem lorentzGroup.ofLinearMap_apply (L : FourVector →ₗ[ℝ] FourVector)
    (h : ∀ u v, minkowski (L u) (L v) = minkowski u v) (x : FourVector) :
    (lorentzGroup.ofLinearMap L h).1 x = L x :=
  rfl

end PhysicsMath.SpaceTime.Minkowski
