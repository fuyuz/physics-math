module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

/-!
# The Cauchy–Schwarz inequality of a positive semidefinite Hermitian form

A Hermitian form `B` with `B x x ≥ 0` need not be an inner product (`B x x` may vanish for
`x ≠ 0`), but it satisfies the inequality of Cauchy and Schwarz.

## Main results
- `norm_sq_le_of_hermitian_nonneg`: `‖B x y‖² ≤ (B x x) (B y y)`
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **Cauchy–Schwarz** for a positive semidefinite Hermitian form. -/
theorem norm_sq_le_of_hermitian_nonneg {B : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ} (hB : B.IsSymm)
    (hpos : ∀ x, 0 ≤ (B x x).re) (x y : V) :
    ‖B x y‖ ^ 2 ≤ (B x x).re * (B y y).re := by
  let core : PreInnerProductSpace.Core ℂ V :=
    { inner := fun x y => B x y
      conj_inner_symm := fun x y => hB.eq y x
      re_inner_nonneg := hpos
      add_left := fun x y z => by rw [map_add, LinearMap.add_apply]
      smul_left := fun x y r => by rw [LinearMap.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] }
  have h := @InnerProductSpace.Core.inner_mul_inner_self_le ℂ V _ _ _ core x y
  change ‖B x y‖ * ‖B y x‖ ≤ (B x x).re * (B y y).re at h
  rwa [← hB.eq x y, RCLike.norm_conj, ← sq] at h

end PhysicsMath.Mathematics
