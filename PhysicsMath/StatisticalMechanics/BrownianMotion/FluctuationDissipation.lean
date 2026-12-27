module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Solution
public import PhysicsMath.StatisticalMechanics.GrandCanonical.Density

/-!
# The strength of the random force (fluctuation–dissipation theorem of the second kind)

A particle in equilibrium with a fluid at temperature `T` has the Maxwell distribution of
velocities, the canonical distribution of its kinetic energy. The Langevin equation keeps this
distribution if and only if `σ² = 2γT`: the strength of the random force is fixed by the friction
and the temperature. Then every initial distribution of velocities relaxes to the Maxwell
distribution. The Boltzmann constant is `1`.

## Physical assumptions
The Langevin equation (`Postulates.lean`), without external force.

## Main definitions
- `maxwell`: the Maxwell distribution `N(0, T/m)` of one velocity component

## Main results
- `maxwell_eq_withDensity_gibbsDensity`: its density is the canonical density of `m v²/2`
  at `β = 1/T`
- `Ensemble.hasLaw_velocity`: the velocity distribution at time `t` for a Gaussian initial one
- `Ensemble.maxwell_stationary_iff`: the Maxwell distribution is stationary iff `σ² = 2γT`
- `Ensemble.tendstoInDistribution_velocity`: every initial distribution tends to `N(0, σ²/(2γm))`
- `Ensemble.eq_of_stationary`: this is the only stationary distribution

## References
- R. Kubo, *The fluctuation-dissipation theorem*, Rep. Prog. Phys. **29**, 255 (1966)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

/-- **The Maxwell distribution** of one component of the velocity of a particle of mass `m` at
temperature `T`: Gaussian with mean `0` and variance `T/m`. -/
noncomputable def maxwell (T m : ℝ) : Measure ℝ :=
  gaussianReal 0 (T / m).toNNReal

/-- **The Maxwell distribution is the canonical distribution** of the kinetic energy `m v²/2` at
the inverse temperature `1/T`. -/
theorem gaussianPDFReal_maxwell {T m : ℝ} (hT : 0 < T) (hm : 0 < m) (v : ℝ) :
    gaussianPDFReal 0 (T / m).toNNReal v
      = gibbsDensity volume (fun v => m * v ^ 2 / 2) T⁻¹ v := by
  have hv : (((T / m).toNNReal : ℝ≥0) : ℝ) = T / m := Real.coe_toNNReal _ (by positivity)
  have hZ : statePartitionFunction volume (fun v => m * v ^ 2 / 2) T⁻¹ = √(2 * π * (T / m)) := by
    have h : (fun v : ℝ => exp (-T⁻¹ * (m * v ^ 2 / 2)))
        = fun v => exp (-(m / (2 * T)) * v ^ 2) := by
      funext x
      congr 1
      field_simp
    rw [statePartitionFunction, h, integral_gaussian]
    congr 1
    field_simp
  rw [gibbsDensity, hZ, gaussianPDFReal, hv, sub_zero, inv_mul_eq_div]
  congr 2
  field_simp

/-- The Maxwell distribution has the canonical density of the kinetic energy. -/
theorem maxwell_eq_withDensity_gibbsDensity {T m : ℝ} (hT : 0 < T) (hm : 0 < m) :
    maxwell T m = volume.withDensity
      fun v => ENNReal.ofReal (gibbsDensity volume (fun v => m * v ^ 2 / 2) T⁻¹ v) := by
  have hv : (T / m).toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    positivity
  rw [maxwell, gaussianReal_of_var_ne_zero 0 hv]
  congr 1
  funext v
  rw [gaussianPDF, gaussianPDFReal_maxwell hT hm]

/-- Equipartition: in the Maxwell distribution the mean kinetic energy is `T/2`. -/
theorem integral_kineticEnergy_maxwell {T m : ℝ} (hT : 0 ≤ T) (hm : 0 < m) :
    ∫ v, m * v ^ 2 / 2 ∂maxwell T m = T / 2 := by
  have h : ∫ v, v ^ 2 ∂maxwell T m = T / m := by
    have := variance_of_integral_eq_zero (μ := maxwell T m) (X := id) aemeasurable_id
      (by simp [maxwell])
    simp only [maxwell, variance_id_gaussianReal, id] at this
    rw [maxwell, ← this, Real.coe_toNNReal _ (by positivity)]
  rw [integral_div, integral_const_mul, h]
  field_simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Particle} {t T : ℝ}

namespace Ensemble

variable (E : Ensemble P)

theorem aemeasurable_velocity_zero_force (S : Particle) (ht : 0 ≤ t) :
    AEMeasurable (E.velocity S 0 t) P := by
  have h : E.velocity S 0 t = fun ω => exp (-S.rate * t) * E.initialVelocity ω
      + S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t :=
    funext (E.velocity_zero_force S t)
  rw [h]
  exact (E.aemeasurable_initialVelocity.const_mul _).add
    (E.hasLaw_noise_mul_noiseIntegral S ht).aemeasurable

/-- The characteristic function of the velocity is the product of those of its two independent
parts. -/
theorem charFun_map_velocity (S : Particle) (ht : 0 ≤ t) (ξ : ℝ) :
    charFun (P.map (E.velocity S 0 t)) ξ
      = charFun (P.map E.initialVelocity) (exp (-S.rate * t) * ξ)
        * Complex.exp (-(noiseVariance S t * ξ ^ 2 / 2 : ℝ)) := by
  have := E.isProbabilityMeasure
  have hZ := E.hasLaw_noise_mul_noiseIntegral S ht
  have hind : IndepFun (fun ω => exp (-S.rate * t) * E.initialVelocity ω)
      (fun ω => S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t) P :=
    (E.indepFun_noiseIntegral S.rate ht).comp (measurable_const_mul (exp (-S.rate * t)))
      (measurable_const_mul (S.noise / S.mass))
  have h : E.velocity S 0 t = fun ω => exp (-S.rate * t) * E.initialVelocity ω
      + S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t :=
    funext (E.velocity_zero_force S t)
  rw [h, hind.charFun_map_fun_add_eq_mul
    (E.aemeasurable_initialVelocity.const_mul _) hZ.aemeasurable, Pi.mul_apply, hZ.map_eq,
    charFun_gaussianReal]
  congr 1
  · have : (fun ω => exp (-S.rate * t) * E.initialVelocity ω)
        = (fun x => exp (-S.rate * t) * x) ∘ E.initialVelocity := rfl
    rw [this, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop)
      E.aemeasurable_initialVelocity, charFun_map_mul]
  · rw [Real.coe_toNNReal _ (noiseVariance_nonneg S ht)]
    push_cast
    ring_nf

/-- **The velocity distribution**: if the initial velocity is Gaussian with mean `0` and variance
`u`, then at time `t` it is Gaussian with variance `e^{-2κt} u + σ²/(2γm) (1 - e^{-2κt})`. -/
theorem hasLaw_velocity (S : Particle) {u : ℝ} (hu : 0 ≤ u)
    (h₀ : HasLaw E.initialVelocity (gaussianReal 0 u.toNNReal) P) (ht : 0 ≤ t) :
    HasLaw (E.velocity S 0 t)
      (gaussianReal 0 (exp (-(2 * S.rate) * t) * u + noiseVariance S t).toNNReal) P := by
  have := E.isProbabilityMeasure
  refine ⟨E.aemeasurable_velocity_zero_force S ht,
    Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  have hsq : exp (-S.rate * t) ^ 2 = exp (-(2 * S.rate) * t) := by
    rw [← exp_natCast_mul]
    ring_nf
  have hv := noiseVariance_nonneg S ht
  rw [E.charFun_map_velocity S ht, h₀.map_eq, charFun_gaussianReal, charFun_gaussianReal,
    ← Complex.exp_add, Real.coe_toNNReal _ hu,
    Real.coe_toNNReal _ (add_nonneg (mul_nonneg (exp_pos _).le hu) hv), ← hsq]
  congr 1
  push_cast
  ring

/-- **The fluctuation–dissipation theorem of the second kind.** Starting from the Maxwell
distribution at temperature `T`, the velocity keeps this distribution if and only if the strength
of the random force is `σ² = 2γT`. -/
theorem maxwell_stationary_iff (S : Particle) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) :
    (∀ t, 0 ≤ t → HasLaw (E.velocity S 0 t) (maxwell T S.mass) P)
      ↔ S.noise ^ 2 = 2 * S.friction * T := by
  have := E.isProbabilityMeasure
  have hm := S.mass_pos
  have hγ := S.friction_pos
  have hu : 0 ≤ T / S.mass := by positivity
  -- The difference of the variances is proportional to `σ² - 2γT`.
  have key : ∀ t : ℝ, exp (-(2 * S.rate) * t) * (T / S.mass) + noiseVariance S t
      = T / S.mass + (S.noise ^ 2 - 2 * S.friction * T) / (2 * S.friction * S.mass)
        * (1 - exp (-(2 * S.rate) * t)) := by
    intro t
    have := hm.ne'
    have := hγ.ne'
    rw [noiseVariance]
    field_simp
    ring
  constructor
  · intro h
    have h1 := (E.hasLaw_velocity S hu h₀ zero_le_one).map_eq
    rw [(h 1 zero_le_one).map_eq, maxwell, gaussianReal_ext_iff] at h1
    have h2 := congrArg NNReal.toReal h1.2
    rw [Real.coe_toNNReal _ hu, Real.coe_toNNReal _ (add_nonneg
      (mul_nonneg (exp_pos _).le hu) (noiseVariance_nonneg S zero_le_one)), key] at h2
    have h3 : 1 - exp (-(2 * S.rate) * 1) ≠ 0 := by
      refine sub_ne_zero.2 (ne_of_gt (exp_lt_one_iff.2 ?_))
      have := S.rate_pos
      linarith
    have h4 : (S.noise ^ 2 - 2 * S.friction * T) / (2 * S.friction * S.mass)
        * (1 - exp (-(2 * S.rate) * 1)) = 0 := by linarith
    have h5 := (div_eq_zero_iff.1 ((mul_eq_zero.1 h4).resolve_right h3)).resolve_right
      (by positivity)
    linarith
  · intro h t ht
    have h1 := E.hasLaw_velocity S hu h₀ ht
    rwa [key, h, sub_self, zero_div, zero_mul, add_zero] at h1

/-- The characteristic function of the velocity tends to that of the Gaussian with variance
`σ²/(2γm)`, whatever the initial distribution is. -/
theorem tendsto_charFun_map_velocity (S : Particle) (ξ : ℝ) :
    Tendsto (fun t => charFun (P.map (E.velocity S 0 t)) ξ) atTop
      (𝓝 (charFun (gaussianReal 0 (S.noise ^ 2 / (2 * S.friction * S.mass)).toNNReal) ξ)) := by
  have := E.isProbabilityMeasure
  have hγ := S.friction_pos
  have hm := S.mass_pos
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) := fun c hc =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  have h1 : Tendsto (fun t => charFun (P.map E.initialVelocity) (exp (-S.rate * t) * ξ)) atTop
      (𝓝 1) := by
    have h := (hexp _ S.rate_pos).mul_const ξ
    rw [zero_mul] at h
    have h0 := (continuous_charFun (μ := P.map E.initialVelocity)).tendsto 0
    rw [charFun_zero, probReal_univ, Complex.ofReal_one] at h0
    exact h0.comp h
  have h2 : Tendsto (noiseVariance S) atTop (𝓝 (S.noise ^ 2 / (2 * S.friction * S.mass))) := by
    have h := (hexp _ (mul_pos two_pos S.rate_pos)).const_sub 1 |>.const_mul
      (S.noise ^ 2 / (2 * S.friction * S.mass))
    rwa [sub_zero, mul_one] at h
  have h3 : Tendsto (fun t => Complex.exp (-(noiseVariance S t * ξ ^ 2 / 2 : ℝ))) atTop
      (𝓝 (Complex.exp (-(S.noise ^ 2 / (2 * S.friction * S.mass) * ξ ^ 2 / 2 : ℝ)))) := by
    have hc : Continuous fun v : ℝ => Complex.exp (-(v * ξ ^ 2 / 2 : ℝ)) := by fun_prop
    exact (hc.tendsto _).comp h2
  have h4 := h1.mul h3
  rw [one_mul] at h4
  have hlim : charFun (gaussianReal 0 (S.noise ^ 2 / (2 * S.friction * S.mass)).toNNReal) ξ
      = Complex.exp (-(S.noise ^ 2 / (2 * S.friction * S.mass) * ξ ^ 2 / 2 : ℝ)) := by
    rw [charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
    congr 1
    push_cast
    ring
  rw [hlim]
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  exact (E.charFun_map_velocity S ht ξ).symm

/-- **Relaxation to equilibrium**: whatever the distribution of the initial velocity is, the
velocity converges in distribution to the Gaussian with variance `σ²/(2γm)` as `t → ∞`. For
`σ² = 2γT` this is the Maxwell distribution. -/
theorem tendstoInDistribution_velocity [IsProbabilityMeasure P] (S : Particle) :
    TendstoInDistribution (fun t : ℝ≥0 => E.velocity S 0 t) atTop id (fun _ => P)
      (gaussianReal 0 (S.noise ^ 2 / (2 * S.friction * S.mass)).toNNReal) where
  forall_aemeasurable t := E.aemeasurable_velocity_zero_force S t.2
  aemeasurable_limit := aemeasurable_id
  tendsto := by
    refine tendsto_of_seq_tendsto fun u hu => ?_
    refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun ξ => ?_
    have h := (E.tendsto_charFun_map_velocity S ξ).comp (NNReal.tendsto_coe_atTop.2 hu)
    simp only [Measure.map_id]
    exact h

/-- **The equilibrium distribution is unique**: a distribution of velocities that does not change
in time is the Gaussian with variance `σ²/(2γm)`. -/
theorem eq_of_stationary (S : Particle) {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : ∀ t, 0 ≤ t → HasLaw (E.velocity S 0 t) μ P) :
    μ = gaussianReal 0 (S.noise ^ 2 / (2 * S.friction * S.mass)).toNNReal := by
  refine Measure.ext_of_charFun (funext fun ξ => ?_)
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (E.tendsto_charFun_map_velocity S ξ)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [(h t ht).map_eq]

end Ensemble

end PhysicsMath.StatisticalMechanics.BrownianMotion
