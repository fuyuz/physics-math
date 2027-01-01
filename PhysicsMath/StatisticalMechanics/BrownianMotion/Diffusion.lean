module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Probability.Independence.Integration
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FluctuationDissipation

/-!
# Velocity correlations, mean square displacement and Einstein's relation

In equilibrium at temperature `T` the velocities at two times have the correlation
`⟨v(0) v(t)⟩ = (T/m) e^{-κt}`, and the mean square displacement is
`⟨(x(t) - x(0))²⟩ = (2T/γ) (t - (1 - e^{-κt})/κ)`. For short times this is `(T/m) t²`, free flight;
for long times it is `2Dt`, diffusion, with **Einstein's relation** `D = T/γ`.

The exponential decay of `C` is that of a friction without memory. A particle that moves with the
fluctuating velocity of the fluid around it has a correlation that decays only as `t^{-d/2}`, and
in two dimensions no diffusion constant: `FluctuatingHydrodynamics/`.

## Physical assumptions
The Langevin equation (`Postulates.lean`) without external force, the Maxwell distribution of the
initial velocity and, for the displacement, `σ² = 2γT` (`FluctuationDissipation.lean`).

## Main definitions
- `velocityCorrelation`: `C(t) = (T/m) e^{-κt}`
- `meanSquareDisplacement`: `(2T/γ) (t - (1 - e^{-κt})/κ)`
- `diffusionConstant`: `D = T/γ`

## Main results
- `Ensemble.integral_velocity_mul_velocity`: `⟨v(0) v(t)⟩ = C(t)`
- `Ensemble.integral_sq_displacement`: the mean square displacement
- `tendsto_meanSquareDisplacement_short`, `tendsto_meanSquareDisplacement_long`: the two regimes

## References
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in
  ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. **322**, 549 (1905)
- L. S. Ornstein, *On the Brownian motion*, Proc. Amsterdam **21**, 96 (1919)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open scoped NNReal Topology

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {S : Particle} {t T : ℝ}

/-- The equilibrium correlation function `C(t) = (T/m) e^{-κt}` of the velocity, for `t ≥ 0`. -/
noncomputable def velocityCorrelation (S : Particle) (T t : ℝ) : ℝ :=
  T / S.mass * exp (-S.rate * t)

/-- The equilibrium mean square displacement `(2T/γ) (t - (1 - e^{-κt})/κ)`. -/
noncomputable def meanSquareDisplacement (S : Particle) (T t : ℝ) : ℝ :=
  2 * T / S.friction * (t - (1 - exp (-S.rate * t)) / S.rate)

/-- The diffusion constant `D = T/γ` of a Brownian particle (Einstein's relation). -/
noncomputable def diffusionConstant (S : Particle) (T : ℝ) : ℝ :=
  T / S.friction

/-- A centred Gaussian variable has mean `0`, finite variance, and its square has the mean equal
to the variance. -/
theorem moments_of_hasLaw_gaussian {X : Ω → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (h : HasLaw X (gaussianReal 0 v.toNNReal) P) :
    MemLp X 2 P ∧ ∫ ω, X ω ∂P = 0 ∧ ∫ ω, X ω ^ 2 ∂P = v := by
  have h2 : MemLp X 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := v.toNNReal) 2
    rw [← h.map_eq] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id h.aemeasurable).1 this
  have h1 : ∫ ω, X ω ∂P = 0 := by rw [h.integral_eq, integral_id_gaussianReal]
  refine ⟨h2, h1, ?_⟩
  rw [← variance_of_integral_eq_zero h.aemeasurable h1, h.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ hv]

namespace Ensemble

variable (E : Ensemble P)

/-- **The velocity autocorrelation function** in equilibrium: `⟨v(0) v(t)⟩ = (T/m) e^{-κt}`. -/
theorem integral_velocity_mul_velocity (S : Particle) (hT : 0 ≤ T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (ht : 0 ≤ t) :
    ∫ ω, E.velocity S 0 0 ω * E.velocity S 0 t ω ∂P = velocityCorrelation S T t := by
  have := E.isProbabilityMeasure
  have hu : 0 ≤ T / S.mass := div_nonneg hT S.mass_pos.le
  obtain ⟨h2, h1, hsq⟩ := moments_of_hasLaw_gaussian hu h₀
  obtain ⟨hZ2, hZ1, -⟩ := moments_of_hasLaw_gaussian (noiseVariance_nonneg S ht)
    (E.hasLaw_noise_mul_noiseIntegral S ht)
  have hind : IndepFun E.initialVelocity
      (fun ω => S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t) P :=
    (E.indepFun_noiseIntegral S.rate ht).comp measurable_id
      (measurable_const_mul (S.noise / S.mass))
  have h0 : ∀ ω, E.velocity S 0 0 ω = E.initialVelocity ω := fun ω =>
    velocity_zero S _ (E.path_zero ω)
  have hsplit : (fun ω => E.velocity S 0 0 ω * E.velocity S 0 t ω)
      = fun ω => exp (-S.rate * t) * E.initialVelocity ω ^ 2 + E.initialVelocity ω
        * (S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t) := by
    funext ω
    rw [h0, E.velocity_zero_force]
    ring
  have hcross := hind.integral_fun_mul_eq_mul_integral h2.aestronglyMeasurable
    hZ2.aestronglyMeasurable
  have i2 : Integrable (fun ω => E.initialVelocity ω
      * (S.noise / S.mass * noiseIntegral S.rate (path E.force ω) t)) P :=
    hind.integrable_mul (h2.integrable one_le_two) (hZ2.integrable one_le_two)
  rw [hsplit, integral_add (h2.integrable_sq.const_mul _) i2, integral_const_mul,
    hsq, hcross, h1, zero_mul, add_zero, velocityCorrelation, mul_comm]

/-- **The mean square displacement** in equilibrium:
`⟨(x(t) - x(0))²⟩ = (2T/γ) (t - (1 - e^{-κt})/κ)`. -/
theorem integral_sq_displacement (S : Particle) (hT : 0 ≤ T)
    (hσ : S.noise ^ 2 = 2 * S.friction * T)
    (h₀ : HasLaw E.initialVelocity (maxwell T S.mass) P) (ht : 0 ≤ t) :
    ∫ ω, (E.position S 0 t ω - E.position S 0 0 ω) ^ 2 ∂P = meanSquareDisplacement S T t := by
  have := E.isProbabilityMeasure
  have hκ := S.rate_pos.ne'
  have hm := S.mass_pos.ne'
  have hγ := S.friction_pos.ne'
  have hu : 0 ≤ T / S.mass := div_nonneg hT S.mass_pos.le
  obtain ⟨h2, h1, hsq⟩ := moments_of_hasLaw_gaussian hu h₀
  -- `Y = w(t) - ∫₀ᵗ e^{-κ(t-s)} dw(s) = ∫₀ᵗ (1 - e^{-κ(t-s)}) dw(s)`.
  set f : ℝ → ℝ := fun s => 1 - exp (-S.rate * (t - s)) with hf
  set f' : ℝ → ℝ := fun s => -(S.rate * exp (-S.rate * (t - s))) with hf'
  have hderiv : ∀ s, HasDerivAt f (f' s) s := by
    intro s
    have h := ((((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp).const_sub 1
    refine h.congr_deriv ?_
    simp only [hf', id]
    ring
  have hf'c : Continuous f' := by
    simp only [hf']
    fun_prop
  obtain ⟨hY, hind⟩ := E.hasLaw_wienerIntegral_and_indepFun hderiv hf'c ht
  set V := ∫ s in 0..t, f s ^ 2 with hV
  have hV0 : 0 ≤ V := intervalIntegral.integral_nonneg ht fun s _ => sq_nonneg _
  have hVeq : V = t - 2 * (1 - exp (-S.rate * t)) / S.rate
      + (1 - exp (-S.rate * t) ^ 2) / (2 * S.rate) := by
    have hG : ∀ s, HasDerivAt (fun s => s - 2 * exp (-S.rate * (t - s)) / S.rate
        + exp (-S.rate * (t - s)) ^ 2 / (2 * S.rate)) (f s ^ 2) s := by
      intro s
      have he := (((hasDerivAt_id s).const_sub t).const_mul (-S.rate)).exp
      have h := ((hasDerivAt_id s).fun_sub ((he.const_mul 2).div_const S.rate)).fun_add
        ((he.fun_pow 2).div_const (2 * S.rate))
      refine h.congr_deriv ?_
      simp only [hf, id]
      field_simp
      ring
    rw [hV, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [sub_self, mul_zero, exp_zero, sub_zero]
    field_simp
    ring
  obtain ⟨hY2, hY1, hYsq⟩ := moments_of_hasLaw_gaussian hV0 hY
  set Y := fun ω => wienerIntegral f f' (path E.force ω) t with hYdef
  set a := (1 - exp (-S.rate * t)) / S.rate with ha
  set b := S.noise / S.friction with hb
  have hdisp : ∀ ω, E.position S 0 t ω - E.position S 0 0 ω
      = a * E.initialVelocity ω + b * Y ω := by
    intro ω
    have hL := E.isLangevinMotion S (F := 0) continuous_zero ω
    have hw := hL.sub_position_zero S ht
    have h00 : E.velocity S 0 0 ω = E.initialVelocity ω := velocity_zero S _ (E.path_zero ω)
    have hwY : Y ω = path E.force ω t - noiseIntegral S.rate (path E.force ω) t := by
      have h3 : ∀ s, f' s * path E.force ω s
          = -(S.rate * exp (-S.rate * (t - s)) * path E.force ω s) := fun s => by
        simp only [hf']
        ring
      simp only [hYdef, noiseIntegral, wienerIntegral, h3, intervalIntegral.integral_neg, hf,
        sub_self, mul_zero, exp_zero, zero_mul, one_mul]
      ring
    rw [hw, h00, E.velocity_zero_force, hwY, ha, hb, Particle.rate]
    simp only [Pi.zero_apply, intervalIntegral.integral_zero]
    field_simp
    ring
  have hcross : ∫ ω, E.initialVelocity ω * Y ω ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral h2.aestronglyMeasurable hY2.aestronglyMeasurable,
      h1, zero_mul]
  have hexpand : (fun ω => (E.position S 0 t ω - E.position S 0 0 ω) ^ 2)
      = fun ω => a ^ 2 * E.initialVelocity ω ^ 2 + 2 * a * b * (E.initialVelocity ω * Y ω)
        + b ^ 2 * Y ω ^ 2 := by
    funext ω
    rw [hdisp]
    ring
  have i1 := h2.integrable_sq.const_mul (a ^ 2)
  have i2 : Integrable (fun ω => 2 * a * b * (E.initialVelocity ω * Y ω)) P :=
    (hind.integrable_mul (h2.integrable one_le_two) (hY2.integrable one_le_two)).const_mul _
  have i3 := hY2.integrable_sq.const_mul (b ^ 2)
  rw [hexpand, integral_add (i1.fun_add i2) i3, integral_add i1 i2, integral_const_mul,
    integral_const_mul, integral_const_mul, hsq, hcross, hYsq, mul_zero, add_zero]
  have hb2 : b ^ 2 = 2 * T / S.friction := by
    rw [hb, div_pow, hσ]
    field_simp
  have hmκ : S.mass = S.friction / S.rate := by
    rw [Particle.rate]
    field_simp
  rw [hb2, hVeq, meanSquareDisplacement, ha, hmκ]
  field_simp
  ring

end Ensemble

/-- **Free flight**: for short times the mean square displacement is `(T/m) t²`. -/
theorem tendsto_meanSquareDisplacement_short (S : Particle) (T : ℝ) :
    Tendsto (fun t => meanSquareDisplacement S T t / t ^ 2) (𝓝[>] 0) (𝓝 (T / S.mass)) := by
  have hκ := S.rate_pos.ne'
  have hγ := S.friction_pos.ne'
  have hm := S.mass_pos.ne'
  -- By l'Hôpital's rule.
  have hf : ∀ t, HasDerivAt (meanSquareDisplacement S T)
      (2 * T / S.friction * (1 - exp (-S.rate * t))) t := by
    intro t
    have he := ((hasDerivAt_id t).const_mul (-S.rate)).exp
    have h := ((hasDerivAt_id t).fun_sub ((he.const_sub 1).div_const S.rate)).const_mul
      (2 * T / S.friction)
    refine h.congr_deriv ?_
    simp only [id]
    field_simp
  have hg : ∀ t : ℝ, HasDerivAt (fun t => t ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have hslope : Tendsto (fun t => (1 - exp (-S.rate * t)) / t) (𝓝[>] 0) (𝓝 S.rate) := by
    have h : HasDerivAt (fun t => 1 - exp (-S.rate * t)) S.rate 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).const_mul (-S.rate)).exp).const_sub 1
      refine this.congr_deriv ?_
      simp
    have := h.tendsto_slope_zero_right
    simp only [zero_add, mul_zero, exp_zero, sub_self, sub_zero, smul_eq_mul] at this
    exact this.congr fun t => by rw [inv_mul_eq_div]
  refine HasDerivAt.lhopital_zero_nhdsGT (Eventually.of_forall hf) (Eventually.of_forall hg)
    ?_ ?_ ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    positivity
  · have h := ((hf 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa [meanSquareDisplacement] using h
  · have h := ((hg 0).continuousAt.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  · have h := hslope.const_mul (T / S.friction)
    have heq : T / S.friction * S.rate = T / S.mass := by
      rw [Particle.rate]
      field_simp
    rw [heq] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have := ht.ne'
    field_simp

/-- **Diffusion and Einstein's relation**: for long times the mean square displacement is `2Dt`
with `D = T/γ`. -/
theorem tendsto_meanSquareDisplacement_long (S : Particle) (T : ℝ) :
    Tendsto (fun t => meanSquareDisplacement S T t / (2 * t)) atTop
      (𝓝 (diffusionConstant S T)) := by
  have hexp : Tendsto (fun t => exp (-S.rate * t)) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos S.rate_pos))
  have h : Tendsto (fun t => T / S.friction
      * (1 - (1 - exp (-S.rate * t)) / S.rate * t⁻¹)) atTop
      (𝓝 (T / S.friction * (1 - (1 - 0) / S.rate * 0))) :=
    (((hexp.const_sub 1).div_const _).mul tendsto_inv_atTop_zero |>.const_sub 1).const_mul _
  rw [mul_zero, sub_zero, mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have := ht.ne'
  have := S.friction_pos.ne'
  rw [meanSquareDisplacement]
  field_simp

end PhysicsMath.StatisticalMechanics.BrownianMotion
