module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.LogAverage
public import PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics.LongTimeTail

/-!
# Diffusion carried by the fluctuations of a fluid

The time integral of the velocity correlation `C(t)` of `LongTimeTail.lean` is the diffusion
constant that the velocity fluctuations of the fluid give to a particle. With `a = ν + D`:

- in three dimensions it converges, and for a particle of Gaussian shape of width `ℓ` it is
  `T/(6π^{3/2} ρ a ℓ)`, which for `D ≪ ν` is the formula of Stokes and Einstein
  `T/(6πηR)` with the viscosity `η = ρν` and `R = √π ℓ`;
- **in two dimensions `∫₀ᵗ C ∼ (T/(8πρa)) log t`: there is no diffusion constant**, and the mean
  square of the displacement `∫₀ᵗ U` grows like `(T/(4πρa)) t log t`.

A particle that only feels the friction `-γv` has, in contrast, a correlation that decays faster
than every power: the tail is the memory of the fluid.

## Physical assumptions
Those of `LongTimeTail.lean`. The mean square of the displacement is written as
`∫₀ᵗ∫₀ᵗ C(|s - r|)`, that is, the velocity is stationary and the average may be taken inside the
integrals. The results in two dimensions are those of this linear theory with a constant `D`; the
nonlinear terms, which change the logarithm there, are not treated.

## Main definitions
- `meanSquareAdvection`: `∫₀ᵗ∫₀ᵗ C(|s - r|) dr ds`

## Main results
- `meanSquareAdvection_eq`: `= 2 ∫₀ᵗ (t - s) C(s) ds`
- `integrableOn_bulkCorrelation`: in three dimensions `C` is integrable over all times
- `integral_bulkCorrelation_gaussian`: **the diffusion constant** in three dimensions
- `tendsto_integral_bulkCorrelation_div_log`, `not_integrableOn_bulkCorrelation`: two dimensions
- `tendsto_meanSquareAdvection_div`: **`t log t` growth** of the mean square displacement
- `tendsto_sqrt_pow_mul_velocityCorrelation`: no tail without the fluid

## References
- B. J. Alder, T. E. Wainwright, *Decay of the velocity autocorrelation function*,
  Phys. Rev. A **1**, 18 (1970)
- M. H. Ernst, E. H. Hauge, J. M. J. van Leeuwen, *Asymptotic time behavior of correlation
  functions*, Phys. Rev. Lett. **25**, 1254 (1970)
-/

@[expose] public section

open Real MeasureTheory Filter Set PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion
open scoped Topology Interval

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {d : ℕ} {a T ρ t ℓ : ℝ} {w : (Fin d → ℝ) → ℝ}

/-- The mean square of the displacement `∫₀ᵗ U` of a particle with a stationary velocity `U` of
correlation `C`: `∫₀ᵗ∫₀ᵗ C(|s - r|) dr ds`. -/
noncomputable def meanSquareAdvection (C : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in 0..t, ∫ r in 0..t, C |s - r|

theorem meanSquareAdvection_eq {C : ℝ → ℝ} (hC : ContinuousOn C (Ici 0)) (ht : 0 ≤ t) :
    meanSquareAdvection C t = 2 * ∫ s in 0..t, (t - s) * C s :=
  integral_integral_abs_sub hC ht

/-- For a form factor with integrable square the correlation is continuous from `t = 0` on. -/
theorem continuousOn_bulkCorrelation (hw : Continuous w) (hw2 : Integrable fun k => w k ^ 2)
    (ha : 0 ≤ a) : ContinuousOn (bulkCorrelation w a T ρ) (Ici 0) := by
  have h : ContinuousOn (fun t => ∫ k, w k ^ 2 * exp (-(a * t) * ∑ j, k j ^ 2)) (Ici 0) := by
    refine continuousOn_of_dominated (bound := fun k => w k ^ 2)
      (fun t _ => ((hw.pow 2).mul (by fun_prop)).aestronglyMeasurable)
      (fun t ht => ae_of_all _ fun k => ?_) hw2 (ae_of_all _ fun k => by fun_prop)
    rw [norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (sq_nonneg _) (exp_le_one_iff.2 ?_)
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg (mul_nonneg ha ht) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  exact continuousOn_const.mul (continuousOn_const.mul h)

theorem bulkCorrelation_nonneg (hT : 0 ≤ T) (hρ : 0 ≤ ρ) : 0 ≤ bulkCorrelation w a T ρ t := by
  have h1 : (0 : ℝ) ≤ (d - 1) / d := by
    rcases d.eq_zero_or_pos with rfl | hd
    · simp
    exact div_nonneg (sub_nonneg.2 (Nat.one_le_cast.2 hd)) (Nat.cast_nonneg d)
  have h2 : 0 ≤ ∫ k, w k ^ 2 * exp (-(a * t) * ∑ j, k j ^ 2) :=
    integral_nonneg fun k => by positivity
  exact mul_nonneg (mul_nonneg h1 (div_nonneg hT hρ)) (mul_nonneg (by positivity) h2)

/-! ### Three dimensions: a diffusion constant -/

/-- **In three dimensions the correlation is integrable over all times**, for every form factor
with integrable square. -/
theorem integrableOn_bulkCorrelation {w : (Fin 3 → ℝ) → ℝ} (hw : Continuous w)
    (hw1 : ∀ k, |w k| ≤ 1) (hw2 : Integrable fun k => w k ^ 2) (ha : 0 < a) :
    IntegrableOn (bulkCorrelation w a T ρ) (Ioi 0) := by
  have hc := continuousOn_bulkCorrelation (T := T) (ρ := ρ) hw hw2 ha.le
  set l := ((3 : ℕ) - 1 : ℝ) / (3 : ℕ) * (T / ρ) * (√(4 * π * a) ^ 3)⁻¹ * w 0 ^ 2
  have htail := (tendsto_sqrt_pow_mul_bulkCorrelation (T := T) (ρ := ρ) hw hw1 ha).norm
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((htail.eventually (gt_mem_nhds (lt_add_one ‖l‖))).and (eventually_ge_atTop 1))
  have hR0 : 0 < R := one_pos.trans_le (hR R le_rfl).2
  rw [← Ioc_union_Ioi_eq_Ioi hR0.le]
  refine IntegrableOn.union ((hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self) ?_
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (a := -(3 / 2)) (by norm_num)
    hR0).const_mul (‖l‖ + 1))
    ((hc.mono fun x hx => hR0.le.trans (le_of_lt hx)).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : R < t) => ?_)
  have ht0 : 0 < t := hR0.trans ht
  have hs : √t ^ 3 = t ^ (3 / 2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht0.le]
    norm_num
  have h := (hR t ht.le).1
  rw [norm_mul, hs, norm_of_nonneg (rpow_nonneg ht0.le _)] at h
  rw [rpow_neg ht0.le, ← div_eq_mul_inv, le_div_iff₀' (rpow_pos_of_pos ht0 _)]
  exact h.le

/-- **The diffusion constant that the fluid gives to a particle of Gaussian shape** in three
dimensions: `∫₀^∞ C dt = T/(6π^{3/2} ρ a ℓ)`, the formula of Stokes and Einstein for a sphere of
radius `√π ℓ` in a fluid of viscosity `ρa`. -/
theorem integral_bulkCorrelation_gaussian (hℓ : 0 < ℓ) (ha : 0 < a) :
    ∫ t in Ioi 0, bulkCorrelation (gaussianFormFactor ℓ : (Fin 3 → ℝ) → ℝ) a T ρ t
      = T / (6 * π * (ρ * a) * (√π * ℓ)) := by
  set c := T / (12 * (π * √π) * ρ) with hc
  have h4 : √(4 * π) = 2 * √π := by
    rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq two_pos.le]
  have hπ3 : √π ^ 3 = π * √π := by rw [pow_succ, sq_sqrt pi_pos.le]
  have hform : ∀ t ∈ Ioi (0 : ℝ),
      bulkCorrelation (gaussianFormFactor ℓ : (Fin 3 → ℝ) → ℝ) a T ρ t
        = c * (√(ℓ ^ 2 + a * t) ^ 3)⁻¹ := by
    intro t (ht : 0 < t)
    rw [bulkCorrelation_gaussian (by positivity), sqrt_mul (by positivity), h4, mul_pow, mul_pow,
      hπ3, hc]
    push_cast
    field_simp
    ring
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun t => -(2 / a) * (√(ℓ ^ 2 + a * t))⁻¹)
      (√(ℓ ^ 2 + a * t) ^ 3)⁻¹ t := by
    intro t (ht : 0 ≤ t)
    have h : 0 < ℓ ^ 2 + a * t := by positivity
    have hs : √(ℓ ^ 2 + a * t) ≠ 0 := by positivity
    have hd := ((((hasDerivAt_id t).const_mul a).const_add (ℓ ^ 2)).sqrt h.ne').fun_inv hs
    refine (hd.const_mul (-(2 / a))).congr_deriv ?_
    simp only [id]
    have := ha.ne'
    field_simp
  have hlim : Tendsto (fun t => -(2 / a) * (√(ℓ ^ 2 + a * t))⁻¹) atTop (𝓝 0) := by
    have h : Tendsto (fun t => √(ℓ ^ 2 + a * t)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop ha))
    simpa using (tendsto_inv_atTop_zero.comp h).const_mul (-(2 / a))
  rw [setIntegral_congr_fun measurableSet_Ioi hform, MeasureTheory.integral_const_mul,
    integral_Ioi_of_hasDerivAt_of_nonneg' hderiv (fun t _ => by positivity) hlim,
    mul_zero, add_zero, sqrt_sq hℓ.le, hc]
  have := ha.ne'
  field_simp
  ring

/-! ### Two dimensions: no diffusion constant -/

variable {w : (Fin 2 → ℝ) → ℝ}

private theorem tendsto_mul_bulkCorrelation (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (ha : 0 < a) :
    Tendsto (fun t => t * bulkCorrelation w a T ρ t) atTop
      (𝓝 (T * w 0 ^ 2 / (8 * π * ρ * a))) := by
  have h := tendsto_sqrt_pow_mul_bulkCorrelation (T := T) (ρ := ρ) hw hw1 ha
  have hl : ((2 : ℕ) - 1 : ℝ) / (2 : ℕ) * (T / ρ) * (√(4 * π * a) ^ 2)⁻¹ * w 0 ^ 2
      = T * w 0 ^ 2 / (8 * π * ρ * a) := by
    rw [sq_sqrt (by positivity)]
    push_cast
    ring
  rw [hl] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [sq_sqrt ht]

/-- **In two dimensions the integral of the correlation grows like `log t`**:
`(∫₀ᵗ C)/log t → T |w_0|²/(8πρa)`. -/
theorem tendsto_integral_bulkCorrelation_div_log (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (hw2 : Integrable fun k => w k ^ 2) (ha : 0 < a) :
    Tendsto (fun t => (∫ s in 0..t, bulkCorrelation w a T ρ s) / log t) atTop
      (𝓝 (T * w 0 ^ 2 / (8 * π * ρ * a))) :=
  tendsto_integral_div_log (continuousOn_bulkCorrelation hw hw2 ha.le)
    (tendsto_mul_bulkCorrelation hw hw1 ha)

/-- **In two dimensions there is no diffusion constant**: the correlation is not integrable over
all times. -/
theorem not_integrableOn_bulkCorrelation (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (hw0 : w 0 ≠ 0) (hw2 : Integrable fun k => w k ^ 2) (ha : 0 < a) (hT : T ≠ 0) (hρ : ρ ≠ 0) :
    ¬ IntegrableOn (bulkCorrelation w a T ρ) (Ioi 0) := by
  intro hint
  have h := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).div_atTop
    tendsto_log_atTop
  have h' := tendsto_integral_bulkCorrelation_div_log (T := T) (ρ := ρ) hw hw1 hw2 ha
  have hne : T * w 0 ^ 2 / (8 * π * ρ * a) ≠ 0 := by
    have := pi_ne_zero
    have := ha.ne'
    positivity
  exact hne (tendsto_nhds_unique h' h)

/-- **In two dimensions the mean square displacement grows like `t log t`**:
`⟨X²⟩/(t log t) → T |w_0|²/(4πρa)`. -/
theorem tendsto_meanSquareAdvection_div (hw : Continuous w) (hw1 : ∀ k, |w k| ≤ 1)
    (hw2 : Integrable fun k => w k ^ 2) (ha : 0 < a) :
    Tendsto (fun t => meanSquareAdvection (bulkCorrelation w a T ρ) t / (t * log t)) atTop
      (𝓝 (T * w 0 ^ 2 / (4 * π * ρ * a))) := by
  -- the correlation is `T/ρ` times the nonnegative one for `T = ρ = 1`
  have hc := continuousOn_bulkCorrelation (T := 1) (ρ := 1) hw hw2 ha.le
  have h0 : ∀ s, 0 ≤ bulkCorrelation w a 1 1 s := fun s =>
    bulkCorrelation_nonneg zero_le_one zero_le_one
  have hint : ∀ x, 0 ≤ x → IntervalIntegrable (bulkCorrelation w a 1 1) volume 0 x :=
    fun x hx => (hc.mono (by
      rw [uIcc_of_le hx]
      exact Icc_subset_Ici_self)).intervalIntegrable
  have h := (tendsto_integral_div_mul_log
    (I := fun s => ∫ r in 0..s, bulkCorrelation w a 1 1 r)
    (fun x hx y hy hxy => intervalIntegral.integral_mono_interval le_rfl hx hxy
      (ae_of_all _ h0) (hint y hy))
    (fun x hx => intervalIntegral.integral_nonneg hx fun s _ => h0 s)
    (tendsto_integral_bulkCorrelation_div_log hw hw1 hw2 ha)).const_mul (T / ρ * 2)
  rw [show T / ρ * 2 * (1 * w 0 ^ 2 / (8 * π * 1 * a)) = T * w 0 ^ 2 / (4 * π * ρ * a) by
    ring] at h
  have e : bulkCorrelation w a T ρ = fun t => T / ρ * bulkCorrelation w a 1 1 t := by
    funext t
    simp only [bulkCorrelation]
    ring
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hm : meanSquareAdvection (bulkCorrelation w a T ρ) t
      = T / ρ * meanSquareAdvection (bulkCorrelation w a 1 1) t := by
    simp only [meanSquareAdvection, e, intervalIntegral.integral_const_mul]
  rw [hm, meanSquareAdvection_eq hc ht, integral_sub_mul_eq_integral_integral hc ht]
  ring

/-! ### Without the fluid -/

/-- **A particle with the friction `-γv` only has no tail**: its velocity correlation, times any
power of `√t`, tends to zero. -/
theorem tendsto_sqrt_pow_mul_velocityCorrelation (S : Particle) (T : ℝ) (n : ℕ) :
    Tendsto (fun t => √t ^ n * velocityCorrelation S T t) atTop (𝓝 0) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n / 2) S.rate S.rate_pos).const_mul
    (T / S.mass)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  have hs : √t ^ n = t ^ ((n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul ht, one_div_mul_eq_div]
  rw [velocityCorrelation, hs]
  ring

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
