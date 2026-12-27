module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import PhysicsMath.ClassicalMechanics.Lagrangian.NaturalLagrangian
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Newtonian.Energy

/-!
# Newton's second law from stationary action

Newton's second law, assumed as a field of `Newtonian.Motion`, is a theorem here: the stationary
paths of the action of `L = m‖v‖²/2 - V(x)` are exactly the motions of the system.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from `Lagrangian/Postulates.lean`).

The system itself is an input: a particle described by `L = m‖v‖²/2 - V(x)` (`natural`), with `V` of
class `C²` on its open domain. Potentials with a singularity, such as `-k/‖x‖`, are covered by
leaving the singular points out of the domain (`Lagrangian/Examples/Kepler.lean`). The theorems of
this file are about paths that are defined for all times and stay in the domain, as `Motion` is.
Motions that reach a singularity are covered by the principle on an open set of times,
`IsStationaryOn`, and by `isStationaryOn_iff_solvesEulerLagrangeOn`
(`Lagrangian/Examples/RadialFall.lean`).

## Main results
- `motionOfIsStationary`: a stationary path is a motion, so it satisfies `m a = F`
- `isStationary_position`: the position of every motion is stationary
- `isStationary_natural_iff_exists_motion`: stationary paths are exactly the motions
- `energy_eq_of_isStationary`: conservation of mechanical energy along stationary paths

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §2, §5, §6
-/

@[expose] public section

open scoped Gradient InnerProductSpace

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S : ConservativeSystem E} {hV : ContDiffOn ℝ 2 S.potential S.domain} {x : ℝ → E}

/-- **Newton's second law from stationary action**: a path making the action of `L = T - V`
stationary is a motion of the system. -/
noncomputable def motionOfIsStationary (hx : IsStationary (natural S hV) x) : Motion S where
  position := x
  velocity := deriv x
  acceleration := deriv (deriv x)
  mem_domain := hx.mem_domain
  hasDerivAt_position := fun t =>
    ((hx.contDiff.differentiable (by norm_num)) t).hasDerivAt
  hasDerivAt_velocity := fun t =>
    (((hx.contDiff.deriv' : ContDiff ℝ 1 (deriv x)).differentiable one_ne_zero) t).hasDerivAt
  second_law :=
    ((solvesEulerLagrange_natural_iff S hV x).1 hx.solvesEulerLagrange).2.2

/-- With a `C²` potential, the trajectory of a motion is twice continuously differentiable. -/
theorem contDiff_position (hV : ContDiffOn ℝ 2 S.potential S.domain) (γ : Motion S) :
    ContDiff ℝ 2 γ.position := by
  have hpos : Differentiable ℝ γ.position := fun t =>
    (γ.hasDerivAt_position t).differentiableAt
  have hv : deriv γ.position = γ.velocity :=
    funext fun t => (γ.hasDerivAt_position t).deriv
  have ha : deriv γ.velocity = γ.acceleration :=
    funext fun t => (γ.hasDerivAt_velocity t).deriv
  have hgrad : ContinuousOn (∇ S.potential) S.domain :=
    (InnerProductSpace.toDual ℝ E).symm.continuous.comp_continuousOn
      (hV.continuousOn_fderiv_of_isOpen S.isOpen_domain (by norm_num))
  have hforce : Continuous fun t => S.force (γ.position t) :=
    (hgrad.comp_continuous hpos.continuous γ.mem_domain).neg
  have hacc : Continuous γ.acceleration := by
    have h : γ.acceleration = fun t => S.mass⁻¹ • S.force (γ.position t) := funext fun t => by
      rw [← γ.second_law t, inv_smul_smul₀ S.mass_pos.ne']
    rw [h]
    exact hforce.const_smul _
  have hvel : ContDiff ℝ 1 γ.velocity :=
    contDiff_one_iff_deriv.2
      ⟨fun t => (γ.hasDerivAt_velocity t).differentiableAt, ha ▸ hacc⟩
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from one_add_one_eq_two.symm, contDiff_succ_iff_deriv]
  exact ⟨hpos, by simp, hv ▸ hvel⟩

/-- Conversely, every motion of the system makes the action of `L = T - V` stationary. -/
theorem isStationary_position (hV : ContDiffOn ℝ 2 S.potential S.domain) (γ : Motion S) :
    IsStationary (natural S hV) γ.position := by
  have hv : deriv γ.position = γ.velocity :=
    funext fun t => (γ.hasDerivAt_position t).deriv
  refine ((solvesEulerLagrange_natural_iff S hV _).2
    ⟨contDiff_position hV γ, γ.mem_domain, fun t => ?_⟩).isStationary
  rw [hv, (γ.hasDerivAt_velocity t).deriv]
  exact γ.second_law t

/-- The stationary paths of `L = T - V` are exactly the trajectories of the motions. -/
theorem isStationary_natural_iff_exists_motion :
    IsStationary (natural S hV) x ↔ ∃ γ : Motion S, γ.position = x := by
  constructor
  · exact fun hx => ⟨motionOfIsStationary hx, rfl⟩
  · rintro ⟨γ, rfl⟩
    exact isStationary_position hV γ

/-- **Conservation of mechanical energy** along stationary paths: `m‖v‖²/2 + V(x)` is the same at
any two times. -/
theorem energy_eq_of_isStationary (hx : IsStationary (natural S hV) x) (t₁ t₂ : ℝ) :
    S.mass / 2 * ‖deriv x t₁‖ ^ 2 + S.potential (x t₁)
      = S.mass / 2 * ‖deriv x t₂‖ ^ 2 + S.potential (x t₂) := by
  simpa only [Motion.energy, Motion.kineticEnergy, motionOfIsStationary,
    real_inner_self_eq_norm_sq] using (motionOfIsStationary hx).energy_eq t₁ t₂

end PhysicsMath.ClassicalMechanics.Lagrangian
