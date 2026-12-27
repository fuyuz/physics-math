module

public import PhysicsMath.ClassicalMechanics.Lagrangian.Newton
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.AngularMomentum
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Momentum

/-!
# Conservation laws of a particle in a potential

Conservation of momentum and angular momentum for stationary paths of `L = m‖v‖²/2 - V(x)`,
obtained from the symmetries of the potential.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

## Main results
- `energyFunction_natural`: the energy function of `L = T - V` is `T + V`
- `momentum_eq_of_isStationary`: `m⟪v, e⟫` is conserved if `V` is invariant under translations
  along `e` (between positions in its domain)
- `angularMomentum_eq_of_isStationary`: `m⟪v, A x⟫` is conserved for every skew-adjoint `A` if
  `V` is invariant under all linear isometries (between positions in its domain)

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §6, §7, §9
-/

@[expose] public section

open scoped InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The energy function `p(v) - L` of the natural Lagrangian is the mechanical energy
`m‖v‖²/2 + V(x)`. -/
theorem energyFunction_natural (S : ConservativeSystem E)
    (hV : ContDiffOn ℝ 2 S.potential S.domain)
    (t : ℝ) (x v : E) :
    (natural S hV).energyFunction t x v = S.mass / 2 * ‖v‖ ^ 2 + S.potential x := by
  have hp : (natural S hV).momentum t x v v = S.mass * ‖v‖ ^ 2 := by
    rw [momentum_natural, ← real_inner_self_eq_norm_sq]
    rfl
  rw [energyFunction, hp]
  simp only [natural]
  ring

variable {S : ConservativeSystem E} {hV : ContDiffOn ℝ 2 S.potential S.domain} {x : ℝ → E}

/-- **Conservation of momentum** for stationary paths: if the potential is invariant under
translations along `e`, then `m⟪v, e⟫` is the same at any two times. -/
theorem momentum_eq_of_isStationary {e : E}
    (hS : ∀ (s : ℝ) (y : E), y ∈ S.domain → y + s • e ∈ S.domain →
      S.potential (y + s • e) = S.potential y)
    (hx : IsStationary (natural S hV) x) (t₁ t₂ : ℝ) :
    S.mass * ⟪deriv x t₁, e⟫_ℝ = S.mass * ⟪deriv x t₂, e⟫_ℝ := by
  have h := momentum_apply_eq_of_translation_invariant (L := natural S hV) (e := e)
    (fun s t y v hy hy' => by simp only [natural, hS s y hy hy']) hx.solvesEulerLagrange t₁ t₂
  rw [momentum_natural, momentum_natural] at h
  exact h

variable [CompleteSpace E]

/-- **Conservation of angular momentum** for stationary paths: if the potential is invariant under
all linear isometries (a central potential), then `m⟪v, A x⟫` is the same at any two times for every
skew-adjoint `A`. -/
theorem angularMomentum_eq_of_isStationary {A : E →L[ℝ] E}
    (hS : ∀ (R : E ≃ₗᵢ[ℝ] E) (y : E), y ∈ S.domain → R y ∈ S.domain →
      S.potential (R y) = S.potential y)
    (hA : A ∈ skewAdjoint (E →L[ℝ] E)) (hx : IsStationary (natural S hV) x) (t₁ t₂ : ℝ) :
    S.mass * ⟪deriv x t₁, A (x t₁)⟫_ℝ = S.mass * ⟪deriv x t₂, A (x t₂)⟫_ℝ := by
  have h := angularMomentum_eq_of_isometry_invariant (L := natural S hV)
    (fun R t y v hy hy' => by simp only [natural, hS R y hy hy', LinearIsometryEquiv.norm_map]) hA
    hx.solvesEulerLagrange t₁ t₂
  rw [momentum_natural, momentum_natural] at h
  exact h

end PhysicsMath.ClassicalMechanics.Lagrangian
