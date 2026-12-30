module

public import PhysicsMath.Mathematics.StieltjesIntegral
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.Renewal

/-!
# The Laplace transform of the waiting times at small `s`

`1 - ψ(s) = ∫ s/(s + 1/τ) dP` behaves like `(πμ/sin(πμ)) (sτ₀)^μ` below the glass transition and
like `⟨τ⟩ s` above it.

## Physical assumptions (inputs that describe the system)
Those of `Renewal`.

## Main results
- `tendsto_oneSubLaplace_div_rpow`: `(1 - ψ(s))/(sτ₀)^μ → πμ/sin(πμ)` for `μ < 1`
- `tendsto_oneSubLaplace_div`: `(1 - ψ(s))/s → ⟨τ⟩` for `μ > 1`

## References
- E. W. Montroll, G. H. Weiss, *Random Walks on Lattices. II*, J. Math. Phys. **6**, 167 (1965)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

open Mathematics

variable {μ τ₀ s : ℝ}

/-! ### The Laplace transform at small `s` -/

/-- `1 - ψ(s) = μ (sτ₀)^μ ∫₀^{1/(sτ₀)} w^{μ-1}/(1+w) dw`. -/
private theorem oneSubLaplace_eq (hμ : 0 < μ) (hτ₀ : 0 < τ₀) (hs : 0 < s) :
    oneSubLaplace μ τ₀ s
      = μ * (s * τ₀) ^ μ * ∫ w in (0 : ℝ)..(s * τ₀)⁻¹, w ^ (μ - 1) / (1 + w) := by
  set a := s * τ₀ with ha
  have ha0 : 0 < a := mul_pos hs hτ₀
  have hsub := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1)
    (fun w : ℝ => w ^ (μ - 1) / (1 + w)) (inv_ne_zero ha0.ne')
  rw [mul_zero, mul_one, smul_eq_mul, inv_inv] at hsub
  have hpow : a ^ μ * a = a ^ (μ + 1) := by rw [rpow_add ha0, rpow_one]
  have h : ∫ w in (0 : ℝ)..a⁻¹, w ^ (μ - 1) / (1 + w)
      = a⁻¹ * ∫ v in (0 : ℝ)..1, (a⁻¹ * v) ^ (μ - 1) / (1 + a⁻¹ * v) := by
    rw [hsub, inv_mul_cancel_left₀ ha0.ne']
  rw [h, oneSubLaplace, integral_trapMeasure hμ.le, intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun v hv => ?_
  have hv0 : 0 < v := hv.1
  have h1 : (a⁻¹ * v) ^ (μ - 1) = v ^ (μ - 1) * a / a ^ μ := by
    rw [mul_rpow (inv_nonneg.mpr ha0.le) hv0.le, inv_rpow ha0.le, rpow_sub_one ha0.ne',
      inv_div]
    ring
  have h2 : s / (s + v / τ₀) = a / (a + v) := by
    have h3 : s + v / τ₀ ≠ 0 := (add_pos hs (div_pos hv0 hτ₀)).ne'
    have h4 : s * τ₀ + v ≠ 0 := (add_pos (mul_pos hs hτ₀) hv0).ne'
    rw [ha]
    field_simp
  have h5 := (rpow_pos_of_pos ha0 μ).ne'
  have h6 : a + v ≠ 0 := (add_pos ha0 hv0).ne'
  rw [h1, h2]
  field_simp

/-- **The Laplace transform at small `s` below the glass transition**:
`(1 - ψ(s))/(sτ₀)^μ → πμ/sin(πμ)`. -/
theorem tendsto_oneSubLaplace_div_rpow (hμ : 0 < μ) (hμ1 : μ < 1) (hτ₀ : 0 < τ₀) :
    Tendsto (fun s => oneSubLaplace μ τ₀ s / (s * τ₀) ^ μ) (𝓝[>] 0)
      (𝓝 (π * μ / sin (π * μ))) := by
  obtain ⟨hint, hval⟩ := integrableOn_and_integral_rpow_div_one_add hμ hμ1
  have hlim : Tendsto (fun s : ℝ => (s * τ₀)⁻¹) (𝓝[>] 0) atTop := by
    have h : Tendsto (fun s : ℝ => τ₀⁻¹ * s⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.const_mul_atTop (inv_pos.mpr hτ₀)
    exact h.congr fun s => by rw [mul_inv, mul_comm]
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hint hlim).const_mul μ
  rw [hval] at h
  rw [show π * μ / sin (π * μ) = μ * (π / sin (π * μ)) by ring]
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have h0 := (rpow_pos_of_pos (mul_pos hs hτ₀) μ).ne'
  rw [oneSubLaplace_eq hμ hτ₀ hs]
  field_simp

/-- **The Laplace transform at small `s` above the glass transition**:
`(1 - ψ(s))/s → ⟨τ⟩`. -/
theorem tendsto_oneSubLaplace_div (hμ : 1 < μ) (hτ₀ : 0 < τ₀) :
    Tendsto (fun s => oneSubLaplace μ τ₀ s / s) (𝓝[>] 0) (𝓝 (meanWait μ τ₀)) := by
  have hμ0 : 0 < μ := zero_lt_one.trans hμ
  have hnn : 0 ≤ᵐ[trapMeasure μ] fun v => τ₀ / v := by
    filter_upwards [ae_trapMeasure_mem μ] with v hv using div_nonneg hτ₀.le hv.1.le
  have hm : AEStronglyMeasurable (fun v : ℝ => τ₀ / v) (trapMeasure μ) :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hl := lintegral_div_trapMeasure hμ0 hτ₀
  rw [ite_eq_left hμ] at hl
  have hint : Integrable (fun v => τ₀ / v) (trapMeasure μ) :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (hl ▸ ENNReal.ofReal_lt_top)⟩
  have hval : ∫ v, τ₀ / v ∂trapMeasure μ = meanWait μ τ₀ := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hl,
      ENNReal.toReal_ofReal (meanWait_pos hμ hτ₀).le]
  rw [← hval]
  have h : Tendsto (fun s => ∫ v, (s + v / τ₀)⁻¹ ∂trapMeasure μ) (𝓝[>] 0)
      (𝓝 (∫ v, τ₀ / v ∂trapMeasure μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun s => Measurable.aestronglyMeasurable (by fun_prop)) ?_ hint ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      filter_upwards [ae_trapMeasure_mem μ] with v hv
      have h1 : 0 < v / τ₀ := div_pos hv.1 hτ₀
      rw [norm_of_nonneg (inv_nonneg.mpr (add_pos hs h1).le), ← inv_div v τ₀]
      exact inv_anti₀ h1 (le_add_of_nonneg_left hs.le)
    · filter_upwards [ae_trapMeasure_mem μ] with v hv
      have h1 : 0 < v / τ₀ := div_pos hv.1 hτ₀
      have h2 : Tendsto (fun s : ℝ => (s + v / τ₀)⁻¹) (𝓝 0) (𝓝 (0 + v / τ₀)⁻¹) :=
        (tendsto_id.add_const _).inv₀ (by rw [zero_add]; exact h1.ne')
      rw [zero_add, inv_div] at h2
      exact h2.mono_left nhdsWithin_le_nhds
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [oneSubLaplace, ← integral_div]
  refine integral_congr_ae (ae_of_all _ fun v => ?_)
  dsimp only
  rw [div_right_comm, div_self hs.ne', one_div]

end PhysicsMath.StatisticalMechanics.GlassyDynamics
