module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Momentum
public import PhysicsMath.Relativity.Dynamics.FreeParticle

/-!
# The motion of a free relativistic particle

## Physical assumptions
- The principle of stationary action, `IsStationary` (from
  `ClassicalMechanics/Lagrangian/Postulates.lean`).

The system is an input: the particle described by `freeParticle`.

## Main results
- `isStationary_freeParticle_iff`: a path is stationary if and only if it is `C²`, slower than light
  and has constant velocity
- `isStationary_freeParticle_iff_uniform`: stationary paths are exactly the uniform motions
  `x₀ + t v₀` with `‖v₀‖ < c`
- `momentum_eq_of_isStationary_freeParticle`, `energy_eq_of_isStationary_freeParticle`:
  conservation of momentum and energy, from the symmetries of the Lagrangian

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §8, §9
-/

@[expose] public section

open scoped InnerProductSpace
open PhysicsMath.ClassicalMechanics PhysicsMath.ClassicalMechanics.Lagrangian

namespace PhysicsMath.Relativity.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {m c : ℝ} {hm : 0 < m} {hc : 0 < c} {x : ℝ → E}

/-- **The free relativistic particle moves with constant velocity**: a path is stationary if and
only if it is `C²`, stays below the speed of light and has the same velocity at all times. -/
theorem isStationary_freeParticle_iff :
    IsStationary (freeParticle m c hm hc) x ↔
      ContDiff ℝ 2 x ∧ (∀ t, ‖deriv x t‖ < c) ∧ ∀ s t, deriv x s = deriv x t := by
  rw [isStationary_iff_solvesEulerLagrange]
  constructor
  · intro h
    have hlt : ∀ t, ‖deriv x t‖ < c := h.mem_domain
    refine ⟨h.contDiff, hlt, fun s t => relativisticMomentum_inj hm hc (hlt s) (hlt t) ?_⟩
    have hp := differentiable_relativisticMomentum_comp m hc h.contDiff.differentiable_deriv_two
      hlt
    have hzero (t : ℝ) : deriv (fun s => relativisticMomentum m c (deriv x s)) t = 0 := by
      have h1 := (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t (hp t).hasDerivAt
      have h2 := h.equation t
      simp only [fun s => momentum_freeParticle (hm := hm) (hc := hc) s (x s) (hlt s),
        force_freeParticle] at h2
      have h3 := DFunLike.congr_fun (h1.unique h2)
        (deriv (fun s => relativisticMomentum m c (deriv x s)) t)
      rw [innerSL_apply_apply, zero_apply] at h3
      exact inner_self_eq_zero.1 h3
    exact is_const_of_deriv_eq_zero hp hzero s t
  · rintro ⟨hx, hlt, hconst⟩
    refine ⟨hx, hlt, fun t => ?_⟩
    have heq : (fun s => (freeParticle m c hm hc).momentum s (x s) (deriv x s))
        = fun _ => innerSL ℝ (relativisticMomentum m c (deriv x 0)) := funext fun s => by
      rw [momentum_freeParticle s (x s) (hlt s), hconst s 0]
    rw [heq, force_freeParticle]
    exact hasDerivAt_const t _

/-- The stationary paths of the free relativistic particle are exactly the uniform motions
`x(t) = x₀ + t v₀` slower than light. -/
theorem isStationary_freeParticle_iff_uniform :
    IsStationary (freeParticle m c hm hc) x ↔
      ∃ x₀ v₀ : E, ‖v₀‖ < c ∧ x = fun t => x₀ + t • v₀ := by
  rw [isStationary_freeParticle_iff]
  constructor
  · rintro ⟨hx, hlt, hconst⟩
    refine ⟨x 0, deriv x 0, hlt 0, funext fun t => ?_⟩
    have h (s : ℝ) : HasDerivAt (fun s => x s - s • deriv x 0) 0 s := by
      have := ((hx.differentiable two_ne_zero s).hasDerivAt).sub
        ((hasDerivAt_id s).smul_const (deriv x 0))
      rwa [one_smul, hconst s 0, sub_self] at this
    have := is_const_of_deriv_eq_zero (fun s => (h s).differentiableAt) (fun s => (h s).deriv) t 0
    rw [zero_smul, sub_zero] at this
    exact sub_eq_iff_eq_add.1 this
  · rintro ⟨x₀, v₀, hv, rfl⟩
    have hderiv (t : ℝ) : deriv (fun t : ℝ => x₀ + t • v₀) t = v₀ := by
      simpa using (((hasDerivAt_id t).smul_const v₀).const_add x₀).deriv
    refine ⟨contDiff_const.add (contDiff_id.smul contDiff_const), fun t => ?_, fun s t => ?_⟩
    · rwa [hderiv]
    · rw [hderiv, hderiv]

/-- **Conservation of momentum**: along a stationary path `γ m v` is the same at any two times. It
follows from the invariance of `L` under translations. -/
theorem momentum_eq_of_isStationary_freeParticle
    (hx : IsStationary (freeParticle m c hm hc) x) (t₁ t₂ : ℝ) :
    relativisticMomentum m c (deriv x t₁) = relativisticMomentum m c (deriv x t₂) := by
  refine ext_inner_right ℝ fun e => ?_
  have h := momentum_apply_eq_of_translation_invariant (L := freeParticle m c hm hc) (e := e)
    (fun _ _ _ _ _ _ => rfl) hx.solvesEulerLagrange t₁ t₂
  rw [momentum_freeParticle _ _ (hx.mem_domain t₁),
    momentum_freeParticle _ _ (hx.mem_domain t₂)] at h
  exact h

/-- **Conservation of energy**: along a stationary path `γ m c²` is the same at any two times. It
follows from the invariance of `L` under time translations. -/
theorem energy_eq_of_isStationary_freeParticle
    (hx : IsStationary (freeParticle m c hm hc) x) (t₁ t₂ : ℝ) :
    gamma c (deriv x t₁) * m * c ^ 2 = gamma c (deriv x t₂) * m * c ^ 2 := by
  have h := energyFunction_eq (L := freeParticle m c hm hc) (fun _ _ _ _ _ _ => rfl)
    hx.solvesEulerLagrange t₁ t₂
  rwa [energyFunction_freeParticle _ _ (hx.mem_domain t₁),
    energyFunction_freeParticle _ _ (hx.mem_domain t₂)] at h

end PhysicsMath.Relativity.Dynamics
