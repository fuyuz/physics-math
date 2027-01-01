module

public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.Mathematics.DipoleEulerEquation
public import PhysicsMath.ParticlePhysics.Skyrmions.Hedgehog

/-!
# The equation of the profile

The energy of the hedgehog is `4π ∫ ℓ(r, f, f') dr`. Its first variation vanishes for all
variations with compact support in `r > 0` (stationary "action" with the radius in the place of the
time) exactly if

  `(r² + 2 sin² f) f'' + 2 r f' + sin 2f (f'² - 1 - sin² f / r²) = 0`.

Solutions obey the virial relation `E₂ = E₄` of Derrick. Far away, where `f` is small, the
linear part of the equation has the solutions `r` and `r⁻²`: the field `π = sin f x̂` of a decaying
solution of the linear equation is that of a dipole.

## Physical assumptions
Those of `Energy.lean`. That a stationary point of the energy among hedgehogs is a stationary point
among all fields (symmetric criticality) is not proved.

## Main definitions
- `hedgehogResidual r f f' f''`, `IsHedgehogSolution f`
- `hedgehogLagrangian`: `ℓ` as a Lagrangian on `r > 0`

## Main results
- `isStationaryOn_hedgehogLagrangian_iff`
- `IsHedgehogSolution.quadraticEnergy_eq_quarticEnergy`: `E₂ = E₄`
- `hasDerivAt_hedgehogResidual_zero`: the linearized equation

## Not covered
The existence of a solution with `f(0) = π`, `f(∞) = 0`; that solutions of the nonlinear equation
behave like those of the linear one far away.

## References
- T. H. R. Skyrme, *A unified field theory of mesons and baryons*, Nucl. Phys. **31**, 556 (1962)
- G. H. Derrick, *Comments on nonlinear wave equations as models for elementary particles*,
  J. Math. Phys. **5**, 1252 (1964)
- G. S. Adkins, C. R. Nappi, E. Witten, *Static properties of nucleons in the Skyrme model*,
  Nucl. Phys. B **228**, 552 (1983)
-/

@[expose] public section

open MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics
  PhysicsMath.ClassicalMechanics.Lagrangian
open scoped Topology ContDiff Real

namespace PhysicsMath.ParticlePhysics.Skyrmions

variable {f : ℝ → ℝ}

/-- The left side of the equation of the profile, at the radius `r` with `f = y`, `f' = p`,
`f'' = q`. -/
noncomputable def hedgehogResidual (r y p q : ℝ) : ℝ :=
  (r ^ 2 + 2 * Real.sin y ^ 2) * q + 2 * r * p
    + Real.sin (2 * y) * (p ^ 2 - 1 - Real.sin y ^ 2 / r ^ 2)

/-- A twice continuously differentiable solution of the equation of the profile on `r > 0`. -/
structure IsHedgehogSolution (f : ℝ → ℝ) : Prop where
  /-- The profile is twice continuously differentiable for `r > 0`. -/
  contDiffOn : ContDiffOn ℝ 2 f (Ioi 0)
  /-- The equation of the profile. -/
  equation : ∀ r, 0 < r → hedgehogResidual r (f r) (deriv f r) (deriv (deriv f) r) = 0

/-- The radial density `ℓ(r, f, f')` as a Lagrangian on `r > 0`. -/
noncomputable def hedgehogLagrangian : Lagrangian ℝ where
  toFun r y p := skyrmeRadialDensity r y p
  domain := {q | 0 < q.1}
  isOpen_domain := isOpen_lt continuous_const continuous_fst
  contDiffOn := by
    intro q (hq : 0 < q.1)
    refine ContDiffAt.contDiffWithinAt ?_
    unfold skyrmeRadialDensity
    refine ContDiffAt.add (by fun_prop) (ContDiffAt.div (by fun_prop) (by fun_prop) ?_)
    exact pow_ne_zero 2 hq.ne'

private theorem momentum_hedgehogLagrangian (r y p : ℝ) :
    hedgehogLagrangian.momentum r y p
      = (r ^ 2 * (2 * p) + 2 * Real.sin y ^ 2 * (2 * p)) • ContinuousLinearMap.id ℝ ℝ := by
  have h : HasDerivAt (fun w => skyrmeRadialDensity r y w)
      (r ^ 2 * (2 * p) + 2 * Real.sin y ^ 2 * (2 * p)) p := by
    have h2 : HasDerivAt (fun w : ℝ => w ^ 2) (2 * p) p := by simpa using hasDerivAt_pow 2 p
    exact ((h2.const_mul (r ^ 2)).add ((h2.const_add 1).const_mul _)).add_const _
  refine h.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [mul_comm]

private theorem force_hedgehogLagrangian (r y p : ℝ) :
    hedgehogLagrangian.force r y p
      = (4 * Real.sin y * Real.cos y * (1 + p ^ 2) + 4 * Real.sin y ^ 3 * Real.cos y / r ^ 2)
        • ContinuousLinearMap.id ℝ ℝ := by
  have h : HasDerivAt (fun z => skyrmeRadialDensity r z p)
      (4 * Real.sin y * Real.cos y * (1 + p ^ 2) + 4 * Real.sin y ^ 3 * Real.cos y / r ^ 2) y := by
    have h2 := (((Real.hasDerivAt_sin y).fun_pow 2).const_mul 2).mul_const (1 + p ^ 2)
    have h4 := ((Real.hasDerivAt_sin y).fun_pow 4).div_const (r ^ 2)
    refine ((h2.const_add (r ^ 2 * p ^ 2)).add h4).congr_deriv ?_
    push_cast
    ring
  refine h.hasFDerivAt.fderiv.trans (ContinuousLinearMap.ext fun w => ?_)
  simp [mul_comm]

private theorem hasDerivAt_of_contDiffOn_two (h : ContDiffOn ℝ 2 f (Ioi 0)) {r : ℝ}
    (hr : 0 < r) : HasDerivAt f (deriv f r) r ∧ HasDerivAt (deriv f) (deriv (deriv f) r) r := by
  have hf' : ContDiffOn ℝ 1 (deriv f) (Ioi 0) := h.deriv_of_isOpen isOpen_Ioi (by norm_num)
  exact ⟨((h.contDiffAt (Ioi_mem_nhds hr)).differentiableAt two_ne_zero).hasDerivAt,
    ((hf'.contDiffAt (Ioi_mem_nhds hr)).differentiableAt one_ne_zero).hasDerivAt⟩

/-- **The first variation**: the radial energy is stationary exactly for the solutions of the
equation of the profile. -/
theorem isStationaryOn_hedgehogLagrangian_iff :
    IsStationaryOn hedgehogLagrangian (Ioi 0) f ↔ IsHedgehogSolution f := by
  rw [isStationaryOn_iff_solvesEulerLagrangeOn]
  have key : ContDiffOn ℝ 2 f (Ioi 0) → ∀ r, 0 < r →
      (HasDerivAt (fun r => hedgehogLagrangian.momentum r (f r) (deriv f r))
          (hedgehogLagrangian.force r (f r) (deriv f r)) r
        ↔ hedgehogResidual r (f r) (deriv f r) (deriv (deriv f) r) = 0) := by
    intro hf r hr
    obtain ⟨h1, h2⟩ := hasDerivAt_of_contDiffOn_two hf hr
    have hP : HasDerivAt
        (fun r => r ^ 2 * (2 * deriv f r) + 2 * Real.sin (f r) ^ 2 * (2 * deriv f r))
        (2 * r * (2 * deriv f r) + r ^ 2 * (2 * deriv (deriv f) r)
          + (2 * (2 * Real.sin (f r) * (Real.cos (f r) * deriv f r)) * (2 * deriv f r)
            + 2 * Real.sin (f r) ^ 2 * (2 * deriv (deriv f) r))) r := by
      have ha : HasDerivAt (fun r : ℝ => r ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have hs : HasDerivAt (fun r => Real.sin (f r) ^ 2)
          (2 * Real.sin (f r) * (Real.cos (f r) * deriv f r)) r := by
        simpa using h1.sin.fun_pow 2
      exact (ha.mul (h2.const_mul 2)).add ((hs.const_mul 2).mul (h2.const_mul 2))
    simp only [momentum_hedgehogLagrangian, force_hedgehogLagrangian]
    have e : ∀ F : ℝ, HasDerivAt
        (fun r => (r ^ 2 * (2 * deriv f r) + 2 * Real.sin (f r) ^ 2 * (2 * deriv f r))
          • ContinuousLinearMap.id ℝ ℝ) (F • ContinuousLinearMap.id ℝ ℝ) r
        ↔ HasDerivAt
          (fun r => r ^ 2 * (2 * deriv f r) + 2 * Real.sin (f r) ^ 2 * (2 * deriv f r)) F r := by
      intro F
      refine ⟨fun h => ?_, fun h => h.smul_const (ContinuousLinearMap.id ℝ ℝ)⟩
      simpa using h.clm_apply (hasDerivAt_const r (1 : ℝ))
    rw [e]
    have hdiff : 2 * r * (2 * deriv f r) + r ^ 2 * (2 * deriv (deriv f) r)
          + (2 * (2 * Real.sin (f r) * (Real.cos (f r) * deriv f r)) * (2 * deriv f r)
            + 2 * Real.sin (f r) ^ 2 * (2 * deriv (deriv f) r))
        = (4 * Real.sin (f r) * Real.cos (f r) * (1 + deriv f r ^ 2)
          + 4 * Real.sin (f r) ^ 3 * Real.cos (f r) / r ^ 2)
          + 2 * hedgehogResidual r (f r) (deriv f r) (deriv (deriv f) r) := by
      rw [hedgehogResidual, Real.sin_two_mul]
      ring
    constructor
    · intro h
      have := h.unique hP
      rw [hdiff] at this
      linarith
    · intro h
      rw [h, mul_zero, add_zero] at hdiff
      exact hdiff ▸ hP
  constructor
  · intro h
    exact ⟨h.contDiffOn, fun r hr => (key h.contDiffOn r hr).1 (h.equation r hr)⟩
  · intro h
    exact ⟨isOpen_Ioi, h.contDiffOn, fun r hr => hr,
      fun r hr => (key h.contDiffOn r hr).2 (h.equation r hr)⟩

/-- **The virial theorem for solutions**: `E₂ = E₄`, if the terms of the two densities are
integrable and the boundary term `r³ f'² + 2 r sin² f (f'² - 1) - sin⁴ f / r` vanishes at both
ends. -/
theorem IsHedgehogSolution.quadraticEnergy_eq_quarticEnergy (h : IsHedgehogSolution f)
    (h2 : IntegrableOn (fun r => r ^ 2 * deriv f r ^ 2 + 2 * Real.sin (f r) ^ 2) (Ioi 0))
    (h4 : IntegrableOn
      (fun r => 2 * Real.sin (f r) ^ 2 * deriv f r ^ 2 + Real.sin (f r) ^ 4 / r ^ 2) (Ioi 0))
    (h0 : Tendsto (fun r => r ^ 3 * deriv f r ^ 2 + 2 * r * Real.sin (f r) ^ 2 * deriv f r ^ 2
      - 2 * r * Real.sin (f r) ^ 2 - Real.sin (f r) ^ 4 / r) (𝓝[>] 0) (𝓝 0))
    (hinf : Tendsto (fun r => r ^ 3 * deriv f r ^ 2 + 2 * r * Real.sin (f r) ^ 2 * deriv f r ^ 2
      - 2 * r * Real.sin (f r) ^ 2 - Real.sin (f r) ^ 4 / r) atTop (𝓝 0)) :
    quadraticEnergy (hedgehogField f) = quarticEnergy (hedgehogField f) := by
  have hd : ∀ r, 0 < r → DifferentiableAt ℝ f r := fun r hr =>
    (hasDerivAt_of_contDiffOn_two h.contDiffOn hr).1.differentiableAt
  obtain ⟨e2, e4⟩ := quadraticEnergy_quarticEnergy_hedgehogField hd
  set W : ℝ → ℝ := fun r => r ^ 3 * deriv f r ^ 2 + 2 * r * Real.sin (f r) ^ 2 * deriv f r ^ 2
      - 2 * r * Real.sin (f r) ^ 2 - Real.sin (f r) ^ 4 / r with hW
  have hWd : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt W
      ((2 * Real.sin (f r) ^ 2 * deriv f r ^ 2 + Real.sin (f r) ^ 4 / r ^ 2)
        - (r ^ 2 * deriv f r ^ 2 + 2 * Real.sin (f r) ^ 2)) r := by
    intro r (hr : 0 < r)
    obtain ⟨h1, h1'⟩ := hasDerivAt_of_contDiffOn_two h.contDiffOn hr
    have hr0 := hr.ne'
    have hs2 := h1.sin.fun_pow 2
    have hp2 := h1'.fun_pow 2
    have hA := (hasDerivAt_pow 3 r).mul hp2
    have hB := (((hasDerivAt_id' r).const_mul 2).mul hs2).mul hp2
    have hC := ((hasDerivAt_id' r).const_mul 2).mul hs2
    have hD := (h1.sin.fun_pow 4).fun_div (hasDerivAt_id' r) hr0
    refine (((hA.add hB).sub hC).sub hD).congr_deriv ?_
    have he := h.equation r hr
    rw [hedgehogResidual, Real.sin_two_mul] at he
    simp only [Pi.mul_apply]
    push_cast
    field_simp
    field_simp at he
    linear_combination (2 * r * deriv f r) * he
  have h00 : W 0 = 0 := by simp [hW]
  have hint := integral_Ioi_of_hasDerivAt_of_tendsto (f := W) (a := 0) (m := 0)
    (continuousWithinAt_Ioi_iff_Ici.1 (by rwa [ContinuousWithinAt, h00])) hWd (h4.sub h2) hinf
  rw [h00, sub_zero, integral_sub h4 h2, sub_eq_zero] at hint
  rw [e2, e4, hint]

/-- **The equation far away**: at `f = 0` the derivative of the equation of the profile is the
linear operator `r² g'' + 2 r g' - 2 g`, whose solutions are `a r + b/r²`
(`dipole_euler_equation_iff`). -/
theorem hasDerivAt_hedgehogResidual_zero (r y p q : ℝ) :
    HasDerivAt (fun ε : ℝ => hedgehogResidual r (ε * y) (ε * p) (ε * q))
      (r ^ 2 * q + 2 * r * p - 2 * y) 0 := by
  have hl : ∀ a : ℝ, HasDerivAt (fun ε : ℝ => ε * a) a 0 := fun a => by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const a
  have hs := (hl y).sin
  have h2s := ((hl y).const_mul 2).sin
  have h := (((((hs.fun_pow 2).const_mul 2).const_add (r ^ 2)).mul (hl q)).add
    ((hl p).const_mul (2 * r))).add
      (h2s.mul ((((hl p).fun_pow 2).sub_const 1).sub ((hs.fun_pow 2).div_const (r ^ 2))))
  refine h.congr_deriv ?_
  simp
  ring

end PhysicsMath.ParticlePhysics.Skyrmions
