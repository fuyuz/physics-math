module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion

/-!
# Response to an external force (fluctuation–dissipation theorem of the first kind)

Under a constant force `F` the mean velocity tends to `F/γ`: the mobility is `μ = 1/γ`, and
Einstein's relation reads `D = μT`. The diffusion constant is the time integral of the velocity
correlation (Green–Kubo formula). The response of the mean velocity to a force is the convolution of
the force with the equilibrium correlation function, divided by `T`.

The Langevin equation is linear, so these response formulas are exact, not only to first order in
the force.

## Physical assumptions
The Langevin equation (`Postulates.lean`). The results about the response hold for every initial
distribution with a finite mean velocity; the temperature enters through `C(t)`.

## Main definitions
- `mobility`: `μ = 1/γ`

## Main results
- `Ensemble.integral_velocity`: the mean velocity under a force `F(t)`
- `Ensemble.tendsto_integral_velocity_const`: the drift velocity is `μF`
- `diffusionConstant_eq_mobility_mul`: `D = μT`
- `integral_velocityCorrelation`: `D = ∫₀^∞ C(t) dt` (Green–Kubo)
- `Ensemble.integral_integral_velocity_mul_velocity`: the same for the ensemble average
- `Ensemble.integral_velocity_impulse`: an impulse `J` changes the mean velocity by `J C(t)/T`
- `Ensemble.integral_velocity_sub_integral_velocity_zero`: a force `F(t)` changes it by
  `(1/T) ∫₀ᵗ C(t - s) F(s) ds`

## References
- M. S. Green, *Markoff random processes and the statistical mechanics of time-dependent phenomena.
  II. Irreversible processes in fluids*, J. Chem. Phys. **22**, 398 (1954)
- R. Kubo, *Statistical-mechanical theory of irreversible processes. I. General theory and simple
  applications to magnetic and conduction problems*, J. Phys. Soc. Japan **12**, 570 (1957)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Particle} {t T : ℝ}
  {F : ℝ → ℝ}

/-- The mobility `μ = 1/γ`: the drift velocity per unit force. -/
noncomputable def mobility (S : Particle) : ℝ :=
  S.friction⁻¹

/-- **Einstein's relation** `D = μT` between diffusion constant and mobility. -/
theorem diffusionConstant_eq_mobility_mul (S : Particle) (T : ℝ) :
    diffusionConstant S T = mobility S * T := by
  rw [diffusionConstant, mobility, inv_mul_eq_div]

/-- **The Green–Kubo formula**: the diffusion constant is the integral of the velocity
correlation function. -/
theorem integral_velocityCorrelation (S : Particle) (T : ℝ) :
    ∫ t in Ioi 0, velocityCorrelation S T t = diffusionConstant S T := by
  have hγ := S.friction_pos.ne'
  have hm := S.mass_pos.ne'
  simp only [velocityCorrelation]
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos S.rate_pos), mul_zero, exp_zero,
    diffusionConstant, Particle.rate]
  field_simp

namespace Ensemble

variable (E : Ensemble P)

/-- **The Green–Kubo formula** for the ensemble:
`D = ∫₀^∞ ⟨v(0) v(t)⟩ dt` in equilibrium. -/
theorem integral_integral_velocity_mul_velocity (S : Particle) {T : ℝ} (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) :
    ∫ t in Ioi 0, ∫ ω, E.velocity S 0 0 ω * E.velocity S 0 t ω ∂P = diffusionConstant S T := by
  rw [← integral_velocityCorrelation]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht =>
    E.integral_velocity_mul_velocity S hT h₀ (le_of_lt ht)

/-- The external force adds `(1/m) ∫₀ᵗ e^{-κ(t-s)} F(s) ds` to the velocity of every outcome. -/
theorem velocity_eq_velocity_zero_force_add (S : Particle) (hF : Continuous F) (t : ℝ) (ω : Ω) :
    E.velocity S F t ω = E.velocity S 0 t ω + expConvolution S.rate F t / S.mass := by
  rw [velocity, velocity_eq_add S hF (E.continuous_path ω), E.velocity_zero_force]

/-- **The mean velocity** under the force `F`. -/
theorem integral_velocity (S : Particle) (hF : Continuous F)
    (h₀ : Integrable E.initialVelocity P) (ht : 0 ≤ t) :
    ∫ ω, E.velocity S F t ω ∂P = exp (-S.rate * t) * (∫ ω, E.initialVelocity ω ∂P)
      + expConvolution S.rate F t / S.mass := by
  have := E.isProbabilityMeasure
  obtain ⟨hZ2, hZ1, -⟩ := moments_of_hasLaw_gaussian (noiseVariance_nonneg S ht)
    (E.hasLaw_noise_mul_noiseIntegral S ht)
  have h : (fun ω => E.velocity S F t ω) = fun ω => exp (-S.rate * t) * E.initialVelocity ω
      + S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t
      + expConvolution S.rate F t / S.mass := by
    funext ω
    rw [E.velocity_eq_velocity_zero_force_add S hF, E.velocity_zero_force]
  have i1 := h₀.const_mul (exp (-S.rate * t))
  have i2 := hZ2.integrable one_le_two
  rw [h, integral_add (i1.fun_add i2) (integrable_const _), integral_add i1 i2,
    integral_const_mul, hZ1, add_zero, integral_const, probReal_univ, one_smul]

/-- **The drift velocity** under a constant force `f` tends to `μf = f/γ`. -/
theorem tendsto_integral_velocity_const (S : Particle) (h₀ : Integrable E.initialVelocity P)
    (f : ℝ) :
    Tendsto (fun t => ∫ ω, E.velocity S (fun _ => f) t ω ∂P) atTop (𝓝 (mobility S * f)) := by
  have hκ := S.rate_pos.ne'
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  have hexp : Tendsto (fun t => exp (-S.rate * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos S.rate_pos))
  have hconv : ∀ t, expConvolution S.rate (fun _ => f) t
      = f * ((1 - exp (-S.rate * t)) / S.rate) := by
    intro t
    have h : ∀ s, HasDerivAt (fun s => f * (exp (-S.rate * (t - s)) / S.rate))
        (exp (-S.rate * (t - s)) * f) s := by
      intro s
      have := ((((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp.div_const
        S.rate).const_mul f
      refine this.congr_deriv ?_
      simp only [id]
      field_simp
    rw [expConvolution, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => h s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, exp_zero, sub_zero]
    ring
  have hlim : Tendsto (fun t => exp (-S.rate * t) * (∫ ω, E.initialVelocity ω ∂P)
      + f * ((1 - exp (-S.rate * t)) / S.rate) / S.mass) atTop
      (𝓝 (0 * (∫ ω, E.initialVelocity ω ∂P) + f * ((1 - 0) / S.rate) / S.mass)) :=
    (hexp.mul_const _).add ((((hexp.const_sub 1).div_const _).const_mul _).div_const _)
  have hval : 0 * (∫ ω, E.initialVelocity ω ∂P) + f * ((1 - 0) / S.rate) / S.mass
      = mobility S * f := by
    rw [mobility, Particle.rate]
    field_simp
    ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [E.integral_velocity S continuous_const h₀ ht, hconv]

/-- **Response to an impulse**: giving every particle the extra momentum `J` at time `0` changes
the mean velocity at time `t` by `J C(t)/T`, where `C` is the equilibrium correlation function. -/
theorem integral_velocity_impulse (S : Particle) (hT : T ≠ 0)
    (h₀ : Integrable E.initialVelocity P) (J : ℝ) (ht : 0 ≤ t) :
    (∫ ω, BrownianMotion.velocity S 0 (E.initialVelocity ω + J / S.mass) (path E.force ω) t ∂P)
      - ∫ ω, E.velocity S 0 t ω ∂P = J / T * velocityCorrelation S T t := by
  have := E.isProbabilityMeasure
  have hm := S.mass_pos.ne'
  have h : ∀ ω, BrownianMotion.velocity S 0 (E.initialVelocity ω + J / S.mass) (path E.force ω) t
      = E.velocity S 0 t ω + exp (-S.rate * t) * (J / S.mass) := by
    intro ω
    rw [velocity, velocity_eq_add S (F := 0) continuous_zero (E.continuous_path ω),
      velocity_eq_add S (F := 0) continuous_zero (E.continuous_path ω)]
    ring
  have hint : Integrable (E.velocity S 0 t) P := by
    obtain ⟨hZ2, -, -⟩ := moments_of_hasLaw_gaussian (noiseVariance_nonneg S ht)
      (E.hasLaw_noise_mul_noiseIntegral S ht)
    have hv : E.velocity S 0 t = fun ω => exp (-S.rate * t) * E.initialVelocity ω
        + S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t :=
      funext (E.velocity_zero_force S t)
    rw [hv]
    exact (h₀.const_mul _).add (hZ2.integrable one_le_two)
  simp only [h]
  rw [integral_add hint (integrable_const _), integral_const, probReal_univ, one_smul,
    add_sub_cancel_left, velocityCorrelation]
  field_simp

/-- **Linear response**: a force `F(t)` changes the mean velocity by
`(1/T) ∫₀ᵗ C(t - s) F(s) ds`, where `C` is the equilibrium correlation function. -/
theorem integral_velocity_sub_integral_velocity_zero (S : Particle) (hT : T ≠ 0)
    (hF : Continuous F) (h₀ : Integrable E.initialVelocity P) (ht : 0 ≤ t) :
    (∫ ω, E.velocity S F t ω ∂P) - ∫ ω, E.velocity S 0 t ω ∂P
      = T⁻¹ * ∫ s in 0..t, velocityCorrelation S T (t - s) * F s := by
  have hm := S.mass_pos.ne'
  have h : ∫ s in 0..t, velocityCorrelation S T (t - s) * F s
      = T / S.mass * expConvolution S.rate F t := by
    rw [expConvolution, ← intervalIntegral.integral_const_mul]
    simp only [velocityCorrelation, mul_assoc]
  have h0 : expConvolution S.rate 0 t = 0 := by simp [expConvolution]
  rw [E.integral_velocity S hF h₀ ht, E.integral_velocity S (F := 0) continuous_zero h₀ ht, h, h0]
  field_simp
  ring

end Ensemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
