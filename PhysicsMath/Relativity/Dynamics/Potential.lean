module

public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Momentum
public import PhysicsMath.ClassicalMechanics.Newtonian.ConservativeSystem
public import PhysicsMath.Relativity.Dynamics.Kinematics

/-!
# A relativistic particle in a potential

A particle of mass `m` in a potential is described by `L = -m c² √(1 - ‖v‖²/c²) - V(x)`, for
velocities below the speed of light and positions in the open domain of `V`. The system is an input:
a `ConservativeSystem` (mass, potential and domain) with `V` of class `C²`.

The potential is a fixed function of the position in one inertial frame, so this description is not
invariant under changes of frame. It describes, for example, a charge in a static electric field,
neglecting the radiation that the charge emits.

## Physical assumptions
- The principle of stationary action, `IsStationary` (from
  `ClassicalMechanics/Lagrangian/Postulates.lean`).

## Main results
- `energyFunction_inPotential`: the energy is `γ m c² + V(x)`
- `isStationary_inPotential_iff`: the equation of motion `d/dt (γ m v) = -∇V(x)`
- `energy_eq_of_isStationary_inPotential`: conservation of `γ m c² + V(x)`
- `momentum_eq_of_isStationary_inPotential`: `⟪γ m v, e⟫` is conserved if `V` is invariant under
  translations along `e`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §16, §17
-/

@[expose] public section

open scoped InnerProductSpace
open PhysicsMath.ClassicalMechanics PhysicsMath.ClassicalMechanics.Lagrangian
open PhysicsMath.ClassicalMechanics.Newtonian

namespace PhysicsMath.Relativity.Dynamics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Lagrangian `L = -m c² √(1 - ‖v‖²/c²) - V(x)` of a relativistic particle in the potential of
the system `S`. -/
noncomputable def inPotential (S : ConservativeSystem E) (c : ℝ) (hc : 0 < c)
    (hV : ContDiffOn ℝ 2 S.potential S.domain) : Lagrangian E where
  toFun := fun _ x v => kineticLagrangian S.mass c v - S.potential x
  domain := {p | p.2.1 ∈ S.domain ∧ ‖p.2.2‖ < c}
  isOpen_domain := (S.isOpen_domain.preimage (continuous_fst.comp continuous_snd)).inter
    (isOpen_lt (continuous_norm.comp (continuous_snd.comp continuous_snd)) continuous_const)
  contDiffOn :=
    ((contDiffOn_kineticLagrangian S.mass hc).comp
        (contDiff_snd.snd.contDiffOn
          (s := {p : ℝ × E × E | p.2.1 ∈ S.domain ∧ ‖p.2.2‖ < c}))
        fun _ hp => hp.2).sub
      (hV.comp contDiff_snd.fst.contDiffOn fun _ hp => hp.1)

variable {S : ConservativeSystem E} {c : ℝ} {hc : 0 < c}
  {hV : ContDiffOn ℝ 2 S.potential S.domain} {x : ℝ → E} {v : E}

/-- The momentum is `γ m v`, seen as a covector. The potential does not contribute. -/
theorem momentum_inPotential (t : ℝ) (y : E) (hv : ‖v‖ < c) :
    (inPotential S c hc hV).momentum t y v = innerSL ℝ (relativisticMomentum S.mass c v) :=
  ((hasFDerivAt_kineticLagrangian S.mass hc hv).sub_const (S.potential y)).fderiv

/-- **The energy** is `γ m c² + V(x)`. -/
theorem energyFunction_inPotential (t : ℝ) (y : E) (hv : ‖v‖ < c) :
    (inPotential S c hc hV).energyFunction t y v
      = gamma c v * S.mass * c ^ 2 + S.potential y := by
  have h := one_sub_sq_div_pos hc hv
  have hr : √(1 - ‖v‖ ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [Lagrangian.energyFunction, momentum_inPotential t y hv, innerSL_apply_apply,
    relativisticMomentum, real_inner_smul_left, real_inner_self_eq_norm_sq]
  simp only [inPotential, kineticLagrangian, gamma_eq]
  have hs := Real.sq_sqrt h.le
  generalize √(1 - ‖v‖ ^ 2 / c ^ 2) = r at hr hs ⊢
  have hv2 : ‖v‖ ^ 2 = c ^ 2 * (1 - r ^ 2) := by
    rw [hs]
    field_simp
    ring
  rw [hv2]
  field_simp
  ring

/-- **Conservation of energy**: along a stationary path `γ m c² + V(x)` is the same at any two
times. -/
theorem energy_eq_of_isStationary_inPotential (hx : IsStationary (inPotential S c hc hV) x)
    (t₁ t₂ : ℝ) :
    gamma c (deriv x t₁) * S.mass * c ^ 2 + S.potential (x t₁)
      = gamma c (deriv x t₂) * S.mass * c ^ 2 + S.potential (x t₂) := by
  have h := energyFunction_eq (L := inPotential S c hc hV) (fun _ _ _ _ _ _ => rfl)
    hx.solvesEulerLagrange t₁ t₂
  rwa [energyFunction_inPotential _ _ (hx.mem_domain t₁).2,
    energyFunction_inPotential _ _ (hx.mem_domain t₂).2] at h

/-- **Conservation of momentum**: if the potential is invariant under translations along `e`, then
`⟪γ m v, e⟫` is the same at any two times. -/
theorem momentum_eq_of_isStationary_inPotential {e : E}
    (hS : ∀ (s : ℝ) (y : E), y ∈ S.domain → y + s • e ∈ S.domain →
      S.potential (y + s • e) = S.potential y)
    (hx : IsStationary (inPotential S c hc hV) x) (t₁ t₂ : ℝ) :
    ⟪relativisticMomentum S.mass c (deriv x t₁), e⟫_ℝ
      = ⟪relativisticMomentum S.mass c (deriv x t₂), e⟫_ℝ := by
  have h := momentum_apply_eq_of_translation_invariant (L := inPotential S c hc hV) (e := e)
    (fun s _ y _ hy hy' => by simp only [inPotential, hS s y hy.1 hy'.1])
    hx.solvesEulerLagrange t₁ t₂
  rw [momentum_inPotential _ _ (hx.mem_domain t₁).2,
    momentum_inPotential _ _ (hx.mem_domain t₂).2] at h
  exact h

variable [CompleteSpace E]

/-- The force of the Lagrangian is `-∇V(x)`, seen as a covector. -/
theorem force_inPotential (t : ℝ) (y v : E) :
    (inPotential S c hc hV).force t y v = innerSL ℝ (S.force y) := by
  change fderiv ℝ (fun z => kineticLagrangian S.mass c v - S.potential z) y = _
  rw [fderiv_const_sub]
  ext w
  simp [ConservativeSystem.force, gradient]

/-- **Relativistic equation of motion**: a path is stationary if and only if it is `C²`, stays in
the domain of the potential and below the speed of light, and `d/dt (γ m v) = -∇V(x)`. -/
theorem isStationary_inPotential_iff :
    IsStationary (inPotential S c hc hV) x ↔
      ContDiff ℝ 2 x ∧ (∀ t, x t ∈ S.domain) ∧ (∀ t, ‖deriv x t‖ < c) ∧
        ∀ t, HasDerivAt (fun s => relativisticMomentum S.mass c (deriv x s))
          (S.force (x t)) t := by
  rw [isStationary_iff_solvesEulerLagrange]
  constructor
  · intro h
    have hlt : ∀ t, ‖deriv x t‖ < c := fun t => (h.mem_domain t).2
    refine ⟨h.contDiff, fun t => (h.mem_domain t).1, hlt, fun t => ?_⟩
    have hp := (differentiable_relativisticMomentum_comp S.mass hc
      h.contDiff.differentiable_deriv_two hlt t).hasDerivAt
    have h1 := (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t hp
    have h2 := h.equation t
    simp only [fun s => momentum_inPotential (S := S) (hc := hc) (hV := hV) s (x s) (hlt s),
      force_inPotential] at h2
    have heq : deriv (fun s => relativisticMomentum S.mass c (deriv x s)) t = S.force (x t) := by
      refine ext_inner_right ℝ fun w => ?_
      exact DFunLike.congr_fun (h1.unique h2) w
    rwa [heq] at hp
  · rintro ⟨hx, hmem, hlt, h⟩
    refine ⟨hx, fun t => ⟨hmem t, hlt t⟩, fun t => ?_⟩
    simp only [fun s => momentum_inPotential (S := S) (hc := hc) (hV := hV) s (x s) (hlt s),
      force_inPotential]
    exact (innerSL ℝ (E := E)).hasFDerivAt.comp_hasDerivAt t (h t)

end PhysicsMath.Relativity.Dynamics
