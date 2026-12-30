module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# Locally finite sums of linear maps

A family of linear maps of which only finitely many do not vanish on any given vector can be summed:
the sum is again a linear map. Pure algebra; no physical assumption is used.

## Main definitions
- `finsumEnd f hf`: the map `v ↦ ∑ᶠ i, f i v`
-/

@[expose] public section

open Function

namespace PhysicsMath.Mathematics

variable {ι R V W : Type*} [Semiring R] [AddCommMonoid V] [Module R V] [AddCommMonoid W]
  [Module R W]

/-- The sum of a family of linear maps of which only finitely many do not vanish on each vector. -/
noncomputable def finsumEnd (f : ι → V →ₗ[R] W) (hf : ∀ v, (support fun i => f i v).Finite) :
    V →ₗ[R] W where
  toFun v := ∑ᶠ i, f i v
  map_add' v w := by
    simp only [map_add]
    exact finsum_add_distrib (hf v) (hf w)
  map_smul' c v := by
    simp only [map_smul, RingHom.id_apply]
    exact ((DistribSMul.toAddMonoidHom W c).map_finsum (hf v)).symm

theorem finsumEnd_apply (f : ι → V →ₗ[R] W) (hf : ∀ v, (support fun i => f i v).Finite) (v : V) :
    finsumEnd f hf v = ∑ᶠ i, f i v :=
  rfl

theorem finsumEnd_apply_eq_sum {f : ι → V →ₗ[R] W} {hf : ∀ v, (support fun i => f i v).Finite}
    {v : V} {s : Finset ι} (hs : ∀ i ∉ s, f i v = 0) : finsumEnd f hf v = ∑ i ∈ s, f i v := by
  rw [finsumEnd_apply]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  by_contra h
  exact hi (hs i h)

end PhysicsMath.Mathematics
