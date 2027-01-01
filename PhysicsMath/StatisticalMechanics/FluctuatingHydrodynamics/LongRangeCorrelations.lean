module

public import PhysicsMath.Mathematics.HeatKernel
public import PhysicsMath.Mathematics.InverseSquareKernel
public import PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics.ModeEquations

/-!
# Long-range correlations of a conserved field out of equilibrium

A conserved density with anisotropic diffusion and noise,
`∂ₜφ = ∑ᵢ Dᵢ ∂ᵢ²φ + ∑ᵢ ∂ᵢ (√(2Bᵢ) ξᵢ)`, with white noise `ξ`. Its mode `k` has the decay rate
`∑ Dᵢkᵢ²` and the noise strength `2 ∑ Bᵢkᵢ²`, hence the stationary spectrum
`S(k) = ∑ Bᵢkᵢ² / ∑ Dᵢkᵢ²`. It does not depend on `k` iff `Bᵢ/Dᵢ` is the same in all directions,
as detailed balance demands; then correlations at equal times have no range. **Otherwise `S` has no
limit at `k = 0`**, and the correlations decay only like a power of the distance.

In two dimensions the stationary correlation at two different points is the integral over all past
times of the noise spread by diffusion. With `yᵢ = xᵢ/√Dᵢ` it is exactly
`-(B₁/D₁ - B₂/D₂) (y₁² - y₂²)/(2π √(D₁D₂) |y|⁴)`, that is `∝ cos 2φ/r²`, which is not integrable
at large distances.

## Physical assumptions
Linear fluctuating hydrodynamics of one conserved field: the equation above, with constant `Dᵢ`
and `Bᵢ` that need not be related. Nothing about a microscopic model is used.

## Main definitions
- `anisotropicSpectrum`: `S(k)`
- `steadyCorrelation`: the correlation at two points of the plane

## Main results
- `integral_anisotropicMode`: a mode has the equal-time variance `S(k)` and decays at its rate
- `anisotropicSpectrum_const_iff`: `S` is constant iff detailed balance holds
- `not_tendsto_anisotropicSpectrum_zero`: **the discontinuity at `k = 0`**, in every dimension
- `steadyCorrelation_eq`: **the power law** in two dimensions
- `not_integrableOn_steadyCorrelation`: the correlation is not integrable

## Not covered
That `steadyCorrelation` is the Fourier transform of the spectrum (both are derived from the same
equation, the one by modes, the other by heat kernels), the correlations in real space for three and
more dimensions, and nonlinear terms.

## References
- P. L. Garrido, J. L. Lebowitz, C. Maes, H. Spohn, *Long-range correlations for conservative
  dynamics*, Phys. Rev. A **42**, 1954 (1990)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {d : ℕ} {B D k : Fin d → ℝ}

/-- The stationary spectrum `S(k) = ∑ Bᵢkᵢ² / ∑ Dᵢkᵢ²`: half the noise strength of the mode `k`,
divided by its decay rate. -/
noncomputable def anisotropicSpectrum (B D k : Fin d → ℝ) : ℝ :=
  (∑ i, B i * k i ^ 2) / ∑ i, D i * k i ^ 2

/-- A mode `k ≠ 0` has a positive decay rate. -/
theorem sum_mul_sq_pos (hD : ∀ i, 0 < D i) (hk : k ≠ 0) : 0 < ∑ i, D i * k i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hk
  exact Finset.sum_pos' (fun j _ => mul_nonneg (hD j).le (sq_nonneg _))
    ⟨i, Finset.mem_univ i, mul_pos (hD i) (sq_pos_of_ne_zero hi)⟩

/-- **A mode of the field**: with the decay rate `γ = ∑ Dᵢkᵢ²` and the noise strength
`σ² = 2 ∑ Bᵢkᵢ²` it keeps the variance `S(k)`, and `⟨a(0) a(t)⟩ = S(k) e^{-γt}`. -/
theorem integral_anisotropicMode {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (E : Ensemble P) (hD : ∀ i, 0 < D i) (hB : ∀ i, 0 ≤ B i) (hk : k ≠ 0)
    (h₀ : HasLaw E.initialVelocity (maxwell (anisotropicSpectrum B D k) 1) P) {t : ℝ}
    (ht : 0 ≤ t) :
    (noisyMode (∑ i, D i * k i ^ 2) (anisotropicSpectrum B D k)
        (sum_mul_sq_pos hD hk)).noise ^ 2 = 2 * ∑ i, B i * k i ^ 2 ∧
    ∫ ω, E.velocity (noisyMode (∑ i, D i * k i ^ 2) (anisotropicSpectrum B D k)
          (sum_mul_sq_pos hD hk)) 0 0 ω
        * E.velocity (noisyMode (∑ i, D i * k i ^ 2) (anisotropicSpectrum B D k)
          (sum_mul_sq_pos hD hk)) 0 t ω ∂P
      = anisotropicSpectrum B D k * exp (-(∑ i, D i * k i ^ 2) * t) := by
  have hγ := sum_mul_sq_pos hD hk
  have hS : 0 ≤ anisotropicSpectrum B D k :=
    div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hB i) (sq_nonneg _)) hγ.le
  refine ⟨?_, integral_noisyMode_mul_noisyMode E hγ hS h₀ ht⟩
  rw [noisyMode_noise_sq hγ hS, anisotropicSpectrum, mul_assoc, mul_div_cancel₀ _ hγ.ne']

/-- Along a coordinate axis the spectrum is `Bᵢ/Dᵢ`, at every wave number. -/
theorem anisotropicSpectrum_single (B D : Fin d → ℝ) (i : Fin d) {q : ℝ} (hq : q ≠ 0) :
    anisotropicSpectrum B D (Pi.single i q) = B i / D i := by
  have h : ∀ C : Fin d → ℝ, ∑ j, C j * (Pi.single i q : Fin d → ℝ) j ^ 2 = C i * q ^ 2 := by
    intro C
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same]
  rw [anisotropicSpectrum, h, h, mul_div_mul_right _ _ (pow_ne_zero 2 hq)]

/-- **The spectrum is the same for all wave vectors iff `Bᵢ/Dᵢ` is the same in all
directions.** -/
theorem anisotropicSpectrum_const_iff (hD : ∀ i, 0 < D i) :
    (∃ c, ∀ k : Fin d → ℝ, k ≠ 0 → anisotropicSpectrum B D k = c)
      ↔ ∀ i j, B i / D i = B j / D j := by
  constructor
  · rintro ⟨c, hc⟩ i j
    have h : ∀ i, B i / D i = c := fun i => by
      rw [← anisotropicSpectrum_single B D i one_ne_zero]
      exact hc _ (Pi.single_eq_zero_iff.not.2 one_ne_zero)
    rw [h i, h j]
  · intro h
    rcases isEmpty_or_nonempty (Fin d) with h0 | ⟨⟨i₀⟩⟩
    · exact ⟨0, fun k hk => (hk (Subsingleton.elim _ _)).elim⟩
    refine ⟨B i₀ / D i₀, fun k hk => ?_⟩
    rw [anisotropicSpectrum, div_eq_iff (sum_mul_sq_pos hD hk).ne', Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h i i₀, ← mul_assoc, div_mul_cancel₀ _ (hD i).ne']

/-- **Out of equilibrium the spectrum has no limit at `k = 0`**: if `Bᵢ/Dᵢ ≠ Bⱼ/Dⱼ`, its value
depends on the direction from which `k = 0` is approached. -/
theorem not_tendsto_anisotropicSpectrum_zero {i j : Fin d} (h : B i / D i ≠ B j / D j) :
    ¬ ∃ l, Tendsto (anisotropicSpectrum B D) (𝓝[≠] 0) (𝓝 l) := by
  rintro ⟨l, hl⟩
  have haxis : ∀ i : Fin d, B i / D i = l := by
    intro i
    have hc : Tendsto (fun q : ℝ => (Pi.single i q : Fin d → ℝ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h := (continuous_single (A := fun _ : Fin d => ℝ) i).tendsto 0
        rw [Pi.single_zero] at h
        exact tendsto_nhdsWithin_of_tendsto_nhds h
      · filter_upwards [self_mem_nhdsWithin] with q hq
        exact Pi.single_eq_zero_iff.not.2 hq
    refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hl.comp hc)
    filter_upwards [self_mem_nhdsWithin] with q hq
    exact (anisotropicSpectrum_single B D i hq).symm
  exact h ((haxis i).trans (haxis j).symm)

/-! ### The correlation in the plane -/

variable {B₁ B₂ D₁ D₂ x₁ x₂ R : ℝ}

/-- **The stationary correlation** of the field at two points of the plane that differ by
`(x₁, x₂) ≠ 0`: the noise `-2 ∑ Bᵢ∂ᵢ²δ` of all past times `τ`, spread by the diffusion over the
time `2τ`. In the variable `s = 2τ` this is `∫₀^∞ -∑ Bᵢ∂ᵢ² p(s, x) ds`, where `p` is the product of
the two heat kernels. -/
noncomputable def steadyCorrelation (B₁ B₂ D₁ D₂ x₁ x₂ : ℝ) : ℝ :=
  ∫ s in Ioi 0, -(B₁ * (heatKernelDeriv₂ D₁ s x₁ * heatKernel D₂ s x₂)
    + B₂ * (heatKernel D₁ s x₁ * heatKernelDeriv₂ D₂ s x₂))

/-- The integrand of `steadyCorrelation` as a combination of `e^{-r/(4s)}/s²` and
`e^{-r/(4s)}/s³`, with `r = x₁²/D₁ + x₂²/D₂`. -/
private theorem steadyIntegrand_eq (B₁ B₂ x₁ x₂ : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) {s : ℝ}
    (hs : 0 < s) :
    -(B₁ * (heatKernelDeriv₂ D₁ s x₁ * heatKernel D₂ s x₂)
        + B₂ * (heatKernel D₁ s x₁ * heatKernelDeriv₂ D₂ s x₂))
      = (4 * π * √(D₁ * D₂))⁻¹ * ((B₁ / D₁ + B₂ / D₂) / 2)
          * (exp (-(x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂) / (4 * s)) / s ^ 2)
        - (4 * π * √(D₁ * D₂))⁻¹ * ((B₁ / D₁ * (x₁ ^ 2 / D₁) + B₂ / D₂ * (x₂ ^ 2 / D₂)) / 4)
          * (exp (-(x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂) / (4 * s)) / s ^ 3) := by
  set y := x₁ ^ 2 / D₁ with hy
  set z := x₂ ^ 2 / D₂ with hz
  set c := (4 * π * √(D₁ * D₂))⁻¹ with hc
  have hkernel : heatKernel D₁ s x₁ * heatKernel D₂ s x₂
      = c * (exp (-(y + z) / (4 * s)) / s) := by
    have he : exp (-(y + z) / (4 * s))
        = exp (-x₁ ^ 2 / (4 * D₁ * s)) * exp (-x₂ ^ 2 / (4 * D₂ * s)) := by
      rw [← exp_add, hy, hz]
      congr 1
      field_simp
      ring
    have hsq : √(4 * π * D₁ * s) * √(4 * π * D₂ * s) = 4 * π * √(D₁ * D₂) * s := by
      rw [← sqrt_mul (by positivity), show 4 * π * D₁ * s * (4 * π * D₂ * s)
        = (4 * π * s) ^ 2 * (D₁ * D₂) by ring, sqrt_mul (sq_nonneg _),
        sqrt_sq (by positivity)]
      ring
    rw [heatKernel, heatKernel, div_mul_div_comm, ← he, hsq, hc]
    field_simp
  have h1 : heatKernelDeriv₂ D₁ s x₁ * heatKernel D₂ s x₂
      = (y / (4 * D₁ * s ^ 2) - 1 / (2 * D₁ * s))
        * (heatKernel D₁ s x₁ * heatKernel D₂ s x₂) := by
    rw [heatKernelDeriv₂, hy]
    field_simp
  have h2 : heatKernel D₁ s x₁ * heatKernelDeriv₂ D₂ s x₂
      = (z / (4 * D₂ * s ^ 2) - 1 / (2 * D₂ * s))
        * (heatKernel D₁ s x₁ * heatKernel D₂ s x₂) := by
    rw [heatKernelDeriv₂, hz]
    field_simp
  rw [h1, h2, hkernel]
  field_simp
  ring

private theorem radius_pos (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    0 < x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂ := by
  rcases hx with hx | hx
  · exact add_pos_of_pos_of_nonneg (div_pos (sq_pos_of_ne_zero hx) hD₁) (by positivity)
  · exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (sq_pos_of_ne_zero hx) hD₂)

private theorem integrableOn_exp_neg_div {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun s => exp (-r / (4 * s)) / s ^ 2) (Ioi 0)
      ∧ IntegrableOn (fun s => exp (-r / (4 * s)) / s ^ 3) (Ioi 0) :=
  ⟨Integrable.of_integral_ne_zero ((integral_exp_neg_div_div_sq hr).trans_ne (by positivity)),
    Integrable.of_integral_ne_zero ((integral_exp_neg_div_div_cube hr).trans_ne (by positivity))⟩

/-- The integral over the past times converges at two different points. -/
theorem integrableOn_steadyCorrelation (B₁ B₂ : ℝ) (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    IntegrableOn (fun s => -(B₁ * (heatKernelDeriv₂ D₁ s x₁ * heatKernel D₂ s x₂)
      + B₂ * (heatKernel D₁ s x₁ * heatKernelDeriv₂ D₂ s x₂))) (Ioi 0) := by
  obtain ⟨i2, i3⟩ := integrableOn_exp_neg_div (radius_pos hD₁ hD₂ hx)
  exact IntegrableOn.congr_fun ((i2.const_mul _).sub (i3.const_mul _))
    (fun s hs => (steadyIntegrand_eq B₁ B₂ x₁ x₂ hD₁ hD₂ hs).symm) measurableSet_Ioi

/-- **The correlation falls off as the inverse square of the distance**, with a quadrupole angular
dependence: with `yᵢ² = xᵢ²/Dᵢ`, it is `-(B₁/D₁ - B₂/D₂) (y₁² - y₂²)/(2π√(D₁D₂) (y₁² + y₂²)²)`.
It vanishes in equilibrium, `B₁/D₁ = B₂/D₂`. -/
theorem steadyCorrelation_eq (hD₁ : 0 < D₁) (hD₂ : 0 < D₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    steadyCorrelation B₁ B₂ D₁ D₂ x₁ x₂
      = -(B₁ / D₁ - B₂ / D₂) * (x₁ ^ 2 / D₁ - x₂ ^ 2 / D₂)
        / (2 * π * √(D₁ * D₂) * (x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂) ^ 2) := by
  have hr := radius_pos hD₁ hD₂ hx
  obtain ⟨i2, i3⟩ := integrableOn_exp_neg_div hr
  rw [steadyCorrelation, setIntegral_congr_fun measurableSet_Ioi
      fun s hs => steadyIntegrand_eq B₁ B₂ x₁ x₂ hD₁ hD₂ hs,
    integral_sub (i2.const_mul _) (i3.const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_div_div_sq hr, integral_exp_neg_div_div_cube hr]
  have := hr.ne'
  have : √(D₁ * D₂) ≠ 0 := by positivity
  field_simp
  ring

/-- **Out of equilibrium the correlation is not integrable at large distances**: its integral over
the half plane `x₁ > R` does not converge. -/
theorem not_integrableOn_steadyCorrelation (hD₁ : 0 < D₁) (hD₂ : 0 < D₂)
    (h : B₁ / D₁ ≠ B₂ / D₂) (R : ℝ) :
    ¬ IntegrableOn (fun x : ℝ × ℝ => steadyCorrelation B₁ B₂ D₁ D₂ x.1 x.2)
      {x | R < x.1} := by
  intro hint
  set f := fun x : ℝ × ℝ => steadyCorrelation B₁ B₂ D₁ D₂ x.1 x.2 with hf
  have hr₁ : 0 < √D₁ := sqrt_pos.2 hD₁
  have hr₂ : 0 < √D₂ := sqrt_pos.2 hD₂
  set K := |B₁ / D₁ - B₂ / D₂| / (2 * π * √(D₁ * D₂)) with hK
  have hK0 : 0 < K := by
    have : 0 < |B₁ / D₁ - B₂ / D₂| := abs_pos.2 (sub_ne_zero.2 h)
    positivity
  -- the wedge `0 ≤ y₂ ≤ y₁/2` in the variables `yᵢ = xᵢ/√Dᵢ`
  set m := √D₂ / (2 * √D₁) with hm
  have hm0 : 0 < m := by positivity
  set R' := max R 0 with hR'
  set W : Set (ℝ × ℝ) := {x | R' < x.1 ∧ 0 ≤ x.2 ∧ x.2 ≤ m * x.1} with hW
  have hWm : MeasurableSet W :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_const measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.const_mul m)))
  have hWi : Integrable (W.indicator f) :=
    (integrable_indicator_iff hWm).2
      (hint.mono_set fun x hx => (le_max_left R 0).trans_lt hx.1)
  have key : ∀ x₁ ∈ Ioi R', K * (12 / 25) * D₁ * m * x₁⁻¹ ≤ ∫ x₂, ‖W.indicator f (x₁, x₂)‖ := by
    intro x₁ hx₁
    have hx0 : 0 < x₁ := (le_max_right R 0).trans_lt hx₁
    have e : (fun x₂ => ‖W.indicator f (x₁, x₂)‖)
        = (Icc 0 (m * x₁)).indicator fun x₂ => ‖f (x₁, x₂)‖ := by
      funext x₂
      have hiff : (x₁, x₂) ∈ W ↔ x₂ ∈ Icc 0 (m * x₁) := and_iff_right (mem_Ioi.1 hx₁)
      by_cases h2 : x₂ ∈ Icc 0 (m * x₁)
      · rw [indicator_of_mem h2, indicator_of_mem (hiff.2 h2)]
      · rw [indicator_of_notMem h2, indicator_of_notMem (mt hiff.1 h2), norm_zero]
    have hsum : ∀ x₂ : ℝ, 0 < x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂ := fun x₂ =>
      add_pos_of_pos_of_nonneg (div_pos (pow_pos hx0 2) hD₁) (div_nonneg (sq_nonneg _) hD₂.le)
    have heq : ∀ x₂, f (x₁, x₂) = -(B₁ / D₁ - B₂ / D₂) * (x₁ ^ 2 / D₁ - x₂ ^ 2 / D₂)
        / (2 * π * √(D₁ * D₂) * (x₁ ^ 2 / D₁ + x₂ ^ 2 / D₂) ^ 2) := fun x₂ =>
      steadyCorrelation_eq hD₁ hD₂ (Or.inl hx0.ne')
    have hint₂ : IntegrableOn (fun x₂ => ‖f (x₁, x₂)‖) (Icc 0 (m * x₁)) := by
      simp only [heq]
      refine (ContinuousOn.div (by fun_prop) (by fun_prop) fun x₂ _ => ?_).norm.integrableOn_Icc
      have := hsum x₂
      have : 0 < √(D₁ * D₂) := by positivity
      positivity
    have hpt : ∀ x₂ ∈ Icc 0 (m * x₁), K * (12 / 25) * D₁ / x₁ ^ 2 ≤ ‖f (x₁, x₂)‖ := by
      intro x₂ hx₂
      set y := x₁ ^ 2 / D₁ with hy
      set z := x₂ ^ 2 / D₂ with hz
      have hy0 : 0 < y := div_pos (pow_pos hx0 2) hD₁
      have hz0 : 0 ≤ z := div_nonneg (sq_nonneg _) hD₂.le
      have hzy : z ≤ y / 4 := by
        rw [hz, div_le_iff₀ hD₂]
        refine (pow_le_pow_left₀ hx₂.1 hx₂.2 2).trans_eq ?_
        rw [hm, hy, mul_pow, div_pow, mul_pow, sq_sqrt hD₁.le, sq_sqrt hD₂.le]
        have := hD₁.ne'
        field_simp
        ring
      have hyz : 0 ≤ y - z := by linarith
      have hratio : 12 / 25 / y ≤ (y - z) / (y + z) ^ 2 := by
        rw [div_le_div_iff₀ hy0 (pow_pos (hsum x₂) 2)]
        have h1 := pow_le_pow_left₀ (hsum x₂).le (show y + z ≤ 5 / 4 * y by linarith) 2
        have h2 := mul_le_mul_of_nonneg_right (show 3 / 4 * y ≤ y - z by linarith) hy0.le
        linear_combination (12 / 25 : ℝ) * h1 + h2
      have hnorm : ‖f (x₁, x₂)‖ = K * ((y - z) / (y + z) ^ 2) := by
        have hden : 0 < 2 * π * √(D₁ * D₂) * (y + z) ^ 2 := by
          have := pow_pos (hsum x₂) 2
          positivity
        rw [heq, ← hz, norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_nonneg hyz,
          abs_of_pos hden, hK, div_mul_div_comm]
      rw [hnorm]
      refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hratio hK0.le)
      rw [hy]
      field_simp
    rw [e, integral_indicator measurableSet_Icc]
    have h := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hint₂
      measurableSet_Icc hpt
    rw [setIntegral_const, volume_real_Icc_of_le (mul_pos hm0 hx0).le, sub_zero,
      smul_eq_mul] at h
    refine le_of_eq_of_le ?_ h
    field_simp
  -- so `1/x₁` would be integrable at infinity
  have hinv : IntegrableOn (fun x₁ : ℝ => K * (12 / 25) * D₁ * m * x₁⁻¹) (Ioi R') := by
    refine Integrable.mono' (hWi.integral_norm_prod_left.integrableOn (s := Ioi R'))
      (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x₁ hx₁
    have hx0 : 0 < x₁ := (le_max_right R 0).trans_lt hx₁
    rw [Real.norm_of_nonneg (by positivity)]
    exact key x₁ hx₁
  refine not_integrableOn_Ioi_inv (a := R') ?_
  have hC : K * (12 / 25) * D₁ * m ≠ 0 := by positivity
  exact IntegrableOn.congr_fun (hinv.const_mul (K * (12 / 25) * D₁ * m)⁻¹)
    (fun x _ => inv_mul_cancel_left₀ hC _) measurableSet_Ioi

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
