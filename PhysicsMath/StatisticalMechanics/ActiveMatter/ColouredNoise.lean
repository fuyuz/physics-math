module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.Mathematics.ExpAbsDoubleIntegral
public import PhysicsMath.Mathematics.LorentzianFourier
public import PhysicsMath.Mathematics.ProcessSecondMoment

/-!
# A particle in a trap driven by noise with a memory

An active particle whose self-propulsion `u(t)` is a random force with the correlation
`⟨u(t) u(s)⟩ = (D/τ) e^{-|t-s|/τ}` moves in a harmonic trap, `x' = -k x + u`. In the stationary
state

`⟨x²⟩ = D/(k (1 + k τ))`.

For `τ = 0` this is equipartition with the temperature `D`. For `τ > 0` the "temperature" `k ⟨x²⟩`
depends on the trap: no single temperature describes the particle, and the relation between the
fluctuations and the static response `1/k` to a force fails.

## Physical assumptions
The equation `x' = -k x + u` and the correlation of the noise (`IsColouredNoise`) are the
description of the particle. Nothing else is assumed about the noise; it need not be Gaussian.

Not covered: the distribution of the position, and moving particles in other potentials.

## Main definitions
- `IsColouredNoise`
- `trappedPosition`: the solution of `x' = -k x + u` with `x(0) = 0`

## Main results
- `hasDerivAt_trappedPosition`
- `tendsto_integral_sq_trappedPosition`: `⟨x²⟩ → D/(k (1 + k τ))`
- `effectiveTemperature_injOn`, `not_tendsto_same_temperature`: it depends on the trap
- `exists_isColouredNoise`: such noise exists

## References
- G. Szamel, *Self-propelled particle in an external potential: Existence of an effective
  temperature*, Phys. Rev. E **90**, 012111 (2014)
-/

@[expose] public section

open Real MeasureTheory Set Filter intervalIntegral Function
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {u : ℝ → Ω → ℝ} {D τ k t : ℝ}

/-- **Noise with a memory**: a process with continuous paths and the correlation
`⟨u(t) u(s)⟩ = (D/τ) e^{-|t-s|/τ}`. -/
structure IsColouredNoise (u : ℝ → Ω → ℝ) (P : Measure Ω) (D τ : ℝ) : Prop where
  continuous : ∀ ω, Continuous fun t => u t ω
  measurable : ∀ t, Measurable (u t)
  memLp : ∀ t, MemLp (u t) 2 P
  correlation : ∀ t s, ∫ ω, u t ω * u s ω ∂P = D / τ * exp (-|t - s| / τ)

/-- The position of the particle that starts at `0`: `x(t) = ∫₀ᵗ e^{-k (t-s)} u(s) ds`. -/
noncomputable def trappedPosition (k : ℝ) (u : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  ∫ s in 0..t, exp (-k * (t - s)) * u s ω

/-- The position obeys `x' = -k x + u`. -/
theorem hasDerivAt_trappedPosition {ω : Ω} (hu : Continuous fun t => u t ω) (k t : ℝ) :
    HasDerivAt (fun t => trappedPosition k u t ω)
      (-k * trappedPosition k u t ω + u t ω) t := by
  have hc : Continuous fun s => exp (k * s) * u s ω := by fun_prop
  have e : ∀ t, trappedPosition k u t ω = exp (-k * t) * ∫ s in 0..t, exp (k * s) * u s ω :=
    fun t => by
      rw [trappedPosition, ← intervalIntegral.integral_const_mul]
      refine integral_congr fun s _ => ?_
      rw [← mul_assoc, ← exp_add]
      ring_nf
  simp only [e]
  have h1 : HasDerivAt (fun t => exp (-k * t)) (exp (-k * t) * -k) t := by
    simpa using ((hasDerivAt_id t).const_mul (-k)).exp
  refine (h1.mul (hc.integral_hasStrictDerivAt 0 t).hasDerivAt).congr_deriv ?_
  have h2 : exp (-k * t) * exp (k * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  linear_combination (u t ω) * h2

/-! ### The mean square -/

/-- The mean square of the position as a double integral of the correlation. -/
private theorem integral_sq_eq [IsFiniteMeasure P] (h : IsColouredNoise u P D τ) (ht : 0 ≤ t) :
    ∫ ω, trappedPosition k u t ω ^ 2 ∂P
      = ∫ s in 0..t, ∫ r in 0..t,
        exp (-k * (t - s)) * exp (-k * (t - r)) * (D / τ * exp (-|s - r| / τ)) := by
  set e : ℝ → ℝ := fun s => exp (-k * (t - s)) with he
  have hec : Continuous e := by
    rw [he]
    fun_prop
  have hum : Measurable (uncurry u) :=
    (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable h.continuous
      fun s => (h.measurable s).stronglyMeasurable).measurable
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hec.continuousOn
  have hcorr : ∀ s r, ∫ ω, e s * u s ω * (e r * u r ω) ∂P
      = e s * e r * (D / τ * exp (-|s - r| / τ)) := fun s r => by
    rw [← h.correlation, ← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun ω => by ring)
  have hbound : ∀ᵐ s ∂volume.restrict (Ioc 0 t),
      ∫ ω, (e s * u s ω) ^ 2 ∂P ≤ C ^ 2 * (D / τ) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hvar : ∫ ω, u s ω ^ 2 ∂P = D / τ := by
      simp only [pow_two]
      rw [h.correlation, sub_self, abs_zero, neg_zero, zero_div, exp_zero, mul_one]
    simp only [mul_pow]
    rw [MeasureTheory.integral_const_mul, hvar]
    refine mul_le_mul_of_nonneg_right ?_ (hvar ▸ integral_nonneg fun _ => sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC s (Ioc_subset_Icc_self hs)) 2
  obtain ⟨hi, hsq⟩ := integral_sq_integral_eq_integral_prod
    (μ := volume.restrict (Ioc 0 t)) (X := fun s ω => e s * u s ω)
    ((hec.measurable.comp measurable_fst).mul hum)
    (ae_of_all _ fun s => (h.memLp s).const_mul (e s)) hbound
  simp only [hcorr] at hi hsq
  simp only [trappedPosition, integral_of_le ht]
  exact hsq.trans (integral_prod _ hi)

/-- The double integral of the correlation: in the times before `t` it is the integral of
`ExpAbsDoubleIntegral.lean`. -/
private theorem double_integral_eq {lam : ℝ} (hkl : lam + k ≠ 0) (ht : 0 ≤ t) :
    ∫ s in 0..t, ∫ r in 0..t,
        exp (-k * (t - s)) * exp (-k * (t - r)) * exp (-lam * |s - r|)
      = 2 / (lam + k) * ((∫ a in 0..t, exp (-(2 * k) * a))
        - exp (-k * t) * memoryIntegral k lam t) := by
  have hrefl : ∀ f : ℝ → ℝ, ∫ x in 0..t, f (t - x) = ∫ x in 0..t, f x := fun f => by
    rw [integral_comp_sub_left, sub_self, sub_zero]
  rw [← integral_integral_exp_abs_weighted hkl ht,
    ← hrefl fun a => ∫ b in 0..t, exp (-k * a) * exp (-k * b) * exp (-lam * |a - b|)]
  refine integral_congr fun s _ => ?_
  rw [← hrefl fun b => exp (-k * (t - s)) * exp (-k * b) * exp (-lam * |t - s - b|)]
  refine integral_congr fun r _ => ?_
  rw [show t - s - (t - r) = -(s - r) by ring, abs_neg]

/-! ### The stationary state -/

/-- The mean square of the position of a particle that started at `0` a time `t` ago. -/
theorem integral_sq_trappedPosition [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hk : 0 < k) (hτ : 0 < τ) (ht : 0 ≤ t) :
    ∫ ω, trappedPosition k u t ω ^ 2 ∂P
      = D / τ * (2 / (1 / τ + k) * ((1 - exp (-(2 * k) * t)) / (2 * k)
        - exp (-k * t) * ∫ b in 0..t, exp (-k * b - 1 / τ * (t - b)))) := by
  have hkl : 1 / τ + k ≠ 0 := (add_pos (div_pos one_pos hτ) hk).ne'
  have e : ∀ s r : ℝ, exp (-k * (t - s)) * exp (-k * (t - r)) * (D / τ * exp (-|s - r| / τ))
      = D / τ * (exp (-k * (t - s)) * exp (-k * (t - r)) * exp (-(1 / τ) * |s - r|)) :=
    fun s r => by
      rw [show -(1 / τ) * |s - r| = -|s - r| / τ by ring]
      ring
  have h2k : ∫ a in 0..t, exp (-(2 * k) * a) = (1 - exp (-(2 * k) * t)) / (2 * k) := by
    have hd : ∀ a, HasDerivAt (fun a => -exp (-(2 * k) * a) / (2 * k)) (exp (-(2 * k) * a)) a :=
      fun a => by
        refine (((hasDerivAt_id' a).const_mul (-(2 * k))).exp.neg.div_const
          (2 * k)).congr_deriv ?_
        have := hk.ne'
        field_simp
    rw [integral_eq_sub_of_hasDerivAt (fun a _ => hd a)
      (Continuous.intervalIntegrable (by fun_prop) _ _), mul_zero, exp_zero]
    ring
  rw [integral_sq_eq h ht]
  simp only [e, intervalIntegral.integral_const_mul]
  rw [double_integral_eq hkl ht, h2k, memoryIntegral]

/-- **The stationary mean square** of the position is `D/(k (1 + k τ))`. -/
theorem tendsto_integral_sq_trappedPosition [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hk : 0 < k) (hτ : 0 < τ) :
    Tendsto (fun t => ∫ ω, trappedPosition k u t ω ^ 2 ∂P) atTop
      (𝓝 (D / (k * (1 + k * τ)))) := by
  set I : ℝ → ℝ := fun t => ∫ b in 0..t, exp (-k * b - 1 / τ * (t - b)) with hI
  have hexp : ∀ c : ℝ, 0 < c → Tendsto (fun t => exp (-c * t)) atTop (𝓝 0) := fun c hc =>
    tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos hc))
  -- the remainder tends to `0`
  have hrem : Tendsto (fun t => exp (-k * t) * I t) atTop (𝓝 0) := by
    have hbound : Tendsto (fun t => exp (-k * t) * (1 / k)) atTop (𝓝 0) := by
      simpa using (hexp k hk).mul_const (1 / k)
    refine squeeze_zero' ?_ ?_ hbound
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact mul_nonneg (exp_pos _).le (integral_nonneg ht fun _ _ => (exp_pos _).le)
    · filter_upwards [eventually_ge_atTop 0] with t ht
      refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
      have hd : ∀ b, HasDerivAt (fun b => -exp (-k * b) / k) (exp (-k * b)) b := fun b => by
        refine (((hasDerivAt_id' b).const_mul (-k)).exp.neg.div_const k).congr_deriv ?_
        field_simp
      have hi : IntervalIntegrable (fun b => exp (-k * b)) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      refine (integral_mono_on ht (Continuous.intervalIntegrable (by fun_prop) _ _) hi
        fun b hb => ?_).trans ?_
      · refine exp_le_exp.2 ?_
        have := mul_nonneg (div_pos one_pos hτ).le (sub_nonneg.2 hb.2)
        linarith
      · rw [integral_eq_sub_of_hasDerivAt (fun b _ => hd b) hi, mul_zero, exp_zero,
          neg_div, neg_div, sub_neg_eq_add]
        have := div_nonneg (exp_pos (-k * t)).le hk.le
        linarith
  have hlim := ((((hexp (2 * k) (mul_pos two_pos hk)).const_sub 1).div_const (2 * k)).sub
    hrem).const_mul (2 / (1 / τ + k)) |>.const_mul (D / τ)
  have e : D / τ * (2 / (1 / τ + k) * ((1 - 0) / (2 * k) - 0)) = D / (k * (1 + k * τ)) := by
    have := hτ.ne'
    have := hk.ne'
    have : 1 + k * τ ≠ 0 := (add_pos one_pos (mul_pos hk hτ)).ne'
    field_simp
    ring
  rw [e] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [integral_sq_trappedPosition h hk hτ ht]

/-- **No single temperature**: for `τ > 0` the product `k ⟨x²⟩` of the stationary state,
`k · D/(k (1 + k τ))`, is different in different traps. -/
theorem effectiveTemperature_injOn (hD : D ≠ 0) (hτ : 0 < τ) :
    InjOn (fun k => k * (D / (k * (1 + k * τ)))) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have h1 : ∀ c : ℝ, 0 < c → c * (D / (c * (1 + c * τ))) = D / (1 + c * τ) := fun c hc => by
    have := hc.ne'
    field_simp
  dsimp only at hab
  rw [h1 a ha, h1 b hb, div_eq_mul_inv, div_eq_mul_inv] at hab
  have := inv_injective (mul_left_cancel₀ hD hab)
  exact mul_right_cancel₀ hτ.ne' (add_left_cancel this)

/-- There are no two traps with the same temperature: `k ⟨x²⟩` of the stationary state cannot
tend to the same number `T` for different `k`. -/
theorem not_tendsto_same_temperature [IsFiniteMeasure P] (h : IsColouredNoise u P D τ)
    (hD : D ≠ 0) (hτ : 0 < τ) {k₁ k₂ : ℝ} (h₁ : 0 < k₁) (h₂ : 0 < k₂) (hk : k₁ ≠ k₂) (T : ℝ) :
    ¬(Tendsto (fun t => k₁ * ∫ ω, trappedPosition k₁ u t ω ^ 2 ∂P) atTop (𝓝 T) ∧
      Tendsto (fun t => k₂ * ∫ ω, trappedPosition k₂ u t ω ^ 2 ∂P) atTop (𝓝 T)) := by
  rintro ⟨a, b⟩
  have e₁ := tendsto_nhds_unique a ((tendsto_integral_sq_trappedPosition h h₁ hτ).const_mul k₁)
  have e₂ := tendsto_nhds_unique b ((tendsto_integral_sq_trappedPosition h h₂ hτ).const_mul k₂)
  exact hk (effectiveTemperature_injOn hD hτ h₁ h₂ (e₁.symm.trans e₂))

/-! ### Such noise exists -/

/-- The product of two cosines that differ in phase, integrated over a period. -/
private theorem integral_cos_add_mul_cos_add (a b : ℝ) :
    ∫ y in (0)..(2 * π), cos (a + y) * cos (b + y) = π * cos (a - b) := by
  have hd : ∀ y, HasDerivAt (fun y => (y * cos (a - b) + sin (a + b + 2 * y) / 2) / 2)
      (cos (a + y) * cos (b + y)) y := fun y => by
    have h1 := (((hasDerivAt_id' y).const_mul 2).const_add (a + b)).sin.div_const 2
    refine ((((hasDerivAt_id' y).mul_const (cos (a - b))).add h1).div_const 2).congr_deriv ?_
    have e1 : a - b = (a + y) - (b + y) := by ring
    have e2 : a + b + 2 * y = (a + y) + (b + y) := by ring
    rw [e1, e2]
    generalize a + y = p
    generalize b + y = q
    rw [cos_sub, cos_add]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun y _ => hd y)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    show a + b + 2 * (2 * π) = a + b + (2 : ℕ) * (2 * π) by norm_num, sin_add_nat_mul_two_pi]
  ring_nf

/-- **Such noise exists**: `√(2D/τ) cos(W t + Φ)` with a random frequency `W` of Cauchy's
distribution of width `1/τ` and a uniform random phase `Φ`. -/
theorem exists_isColouredNoise (hD : 0 ≤ D) (hτ : 0 < τ) :
    ∃ (P : Measure (ℝ × ℝ)) (u : ℝ → ℝ × ℝ → ℝ), IsProbabilityMeasure P
      ∧ IsColouredNoise u P D τ := by
  have hw : 0 < 1 / τ := div_pos one_pos hτ
  have hwn : ∀ w, 0 ≤ lorentzian (1 / τ) w := fun w => by
    unfold lorentzian
    positivity
  set ν : Measure ℝ := volume.withDensity fun w => ENNReal.ofReal (lorentzian (1 / τ) w) with hν
  set φ : Measure ℝ := ENNReal.ofReal (2 * π)⁻¹ • volume.restrict (Ioc 0 (2 * π)) with hφ
  -- the two distributions are probability measures
  have h0 : ∫ w, lorentzian (1 / τ) w = 1 := by
    have h := integral_exp_mul_lorentzian hw 0
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul,
      abs_zero, mul_zero, exp_zero, Complex.ofReal_one] at h
    rw [integral_complex_ofReal] at h
    exact_mod_cast h
  have hνp : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_lorentzian hw) (ae_of_all _ hwn), h0,
      ENNReal.ofReal_one]
  have hφp : IsProbabilityMeasure φ := by
    constructor
    rw [hφ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
      ENNReal.ofReal_one]
  set A := √(2 * D / τ) with hA
  set u : ℝ → ℝ × ℝ → ℝ := fun t p => A * cos (p.1 * t + p.2) with hu
  have hum : ∀ t, Measurable (u t) := fun t => by
    rw [hu]
    fun_prop
  have hbound : ∀ t p, ‖u t p‖ ≤ A := fun t p => by
    rw [hu, norm_mul, norm_of_nonneg (sqrt_nonneg _)]
    exact mul_le_of_le_one_right (sqrt_nonneg _) (abs_cos_le_one _)
  have hmem : ∀ t, MemLp (u t) 2 (ν.prod φ) := fun t =>
    MemLp.of_bound (hum t).aestronglyMeasurable A (ae_of_all _ (hbound t))
  refine ⟨ν.prod φ, u, inferInstance, ⟨fun p => by
    rw [hu]
    fun_prop, hum, hmem, fun t s => ?_⟩⟩
  -- average over the phase
  have hphase : ∀ w, ∫ y, u t (w, y) * u s (w, y) ∂φ = D / τ * cos (w * (t - s)) := fun w => by
    have hA2 : A ^ 2 = 2 * D / τ := sq_sqrt (div_nonneg (by linarith) hτ.le)
    have e : ∀ y, u t (w, y) * u s (w, y)
        = A ^ 2 * (cos (w * t + y) * cos (w * s + y)) := fun y => by
      simp only [hu]
      ring
    simp only [e]
    rw [hφ, MeasureTheory.integral_smul_measure, MeasureTheory.integral_const_mul,
      ← intervalIntegral.integral_of_le (by positivity), integral_cos_add_mul_cos_add, ← mul_sub,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul, hA2]
    have := pi_ne_zero
    field_simp
  have hint : Integrable (fun p => u t p * u s p) (ν.prod φ) := (hmem t).integrable_mul (hmem s)
  rw [integral_prod _ hint]
  simp only [hphase]
  -- average over the frequency
  have hcos : ∫ w, cos (w * (t - s)) ∂ν = exp (-|t - s| / τ) := by
    have h := integral_exp_mul_lorentzian hw (t - s)
    have hi : Integrable fun v : ℝ =>
        Complex.exp (-(Complex.I * (t - s : ℝ) * v)) * lorentzian (1 / τ) v := by
      refine (integrable_lorentzian hw).ofReal.bdd_mul (c := 1) (by
        exact (by fun_prop : Continuous fun v : ℝ =>
          Complex.exp (-(Complex.I * (t - s : ℝ) * v))).aestronglyMeasurable)
        (ae_of_all _ fun v => ?_)
      rw [Complex.norm_exp]
      simp
    have hre := congrArg Complex.re h
    rw [← RCLike.re_eq_complex_re, ← integral_re hi, RCLike.re_eq_complex_re,
      Complex.ofReal_re] at hre
    rw [hν, integral_withDensity_eq_integral_toReal_smul
      (by
        have := (continuous_lorentzian hw.ne').measurable
        fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      show -|t - s| / τ = -(1 / τ) * |t - s| by ring, ← hre]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    simp only [ENNReal.toReal_ofReal (hwn v), smul_eq_mul,
      Complex.re_mul_ofReal, Complex.exp_re]
    simp [mul_comm]
  rw [MeasureTheory.integral_const_mul, hcos]

end PhysicsMath.StatisticalMechanics.ActiveMatter
