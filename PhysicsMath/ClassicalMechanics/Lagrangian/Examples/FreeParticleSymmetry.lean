module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Natural
public import PhysicsMath.ClassicalMechanics.Newtonian.Examples.FreeParticle

/-!
# Example: translation symmetry of the free particle

Every constant vector field is a symmetry of the free particle, which shows that
`IsInfinitesimalSymmetry` can be satisfied.

## Main results
- `isInfinitesimalSymmetry_freeParticle`: translations are symmetries
- `momentum_eq_freeParticle`: every component of the momentum is conserved
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Translations along any vector `e` are symmetries of the free particle. -/
theorem isInfinitesimalSymmetry_freeParticle (m : ℝ) (hm : 0 < m) (e : E) :
    IsInfinitesimalSymmetry (natural (freeParticle E m hm) contDiffOn_const) (fun _ => e) 0 :=
  isInfinitesimalSymmetry_translation fun _ _ _ _ _ _ => rfl

/-- Every component `m⟪v, e⟫` of the momentum of a free particle is conserved. -/
theorem momentum_eq_freeParticle {m : ℝ} {hm : 0 < m} {x : ℝ → E}
    (hx : IsStationary (natural (freeParticle E m hm) contDiffOn_const) x) (e : E) (t₁ t₂ : ℝ) :
    m * ⟪deriv x t₁, e⟫_ℝ = m * ⟪deriv x t₂, e⟫_ℝ :=
  momentum_eq_of_isStationary (fun _ _ _ _ => rfl) hx t₁ t₂

end PhysicsMath.ClassicalMechanics.Lagrangian
