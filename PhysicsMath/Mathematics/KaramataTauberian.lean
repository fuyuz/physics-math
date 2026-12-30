module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Distributions.Gamma
public import PhysicsMath.Mathematics.MomentConvergence

/-!
# Karamata's Tauberian theorem

Let `U` be a measure on `[0, ∞)` with the Laplace transform `Û(s) = ∫ e^{-sx} U(dx)`, finite for
`s > 0`. If `s^ρ Û(s) → c` for `s → 0+`, then `U([0,t]) / t^ρ → c / Γ(1+ρ)` for `t → ∞`, and for
`ρ > 0` also the weighted integrals converge:
`t^{-ρ} ∫_{[0,t]} f(x/t) U(dx) → (c / Γ(1+ρ)) ∫₀¹ f(x) ρ x^{ρ-1} dx`.
The proof is the classical one with polynomials in `e^{-x}`.

## References
- W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Real
open scoped Topology ENNReal

namespace PhysicsMath.Mathematics

variable {U : Measure ℝ} {ρ c : ℝ} {f : ℝ → ℝ}

/-- A measure with a finite Laplace transform is finite on bounded intervals `[0, t]`. -/
theorem measure_Icc_lt_top_of_integrable_exp
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => exp (-(s * x))) U) (t : ℝ) :
    U (Icc 0 t) < ∞ := by
  have h := (hint 1 one_pos).measure_ge_lt_top (exp_pos (-t))
  refine lt_of_le_of_lt (measure_mono fun x hx => ?_) h
  simpa using hx.2

/-- The image of `s^ρ e^{-sx} U(dx)` under `x ↦ e^{-sx}`. -/
private noncomputable def expImage (U : Measure ℝ) (ρ s : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (s ^ ρ) • U.withDensity fun x => ENNReal.ofReal (exp (-(s * x)))).map
    fun x => exp (-(s * x))

private theorem integral_expImage {s : ℝ} (hs : 0 < s) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂expImage U ρ s = s ^ ρ * ∫ x, exp (-(s * x)) * g (exp (-(s * x))) ∂U := by
  rw [expImage, integral_map (by fun_prop) hg.aestronglyMeasurable, integral_smul_measure,
    ENNReal.toReal_ofReal (rpow_nonneg hs.le _), integral_withDensity_eq_integral_toReal_smul
      (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), smul_eq_mul]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le, smul_eq_mul]

private theorem isFiniteMeasure_expImage {s : ℝ}
    (hint : Integrable (fun x => exp (-(s * x))) U) : IsFiniteMeasure (expImage U ρ s) := by
  have : IsFiniteMeasure (U.withDensity fun x => ENNReal.ofReal (exp (-(s * x)))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  have := Measure.smul_finite
    (U.withDensity fun x => ENNReal.ofReal (exp (-(s * x)))) (ENNReal.ofReal_ne_top (r := s ^ ρ))
  unfold expImage
  infer_instance

private theorem ae_expImage_mem (hU : ∀ᵐ x ∂U, 0 ≤ x) {s : ℝ} (hs : 0 < s) :
    ∀ᵐ y ∂expImage U ρ s, y ∈ Icc (0 : ℝ) 1 := by
  rw [expImage, ae_map_iff (by fun_prop)
    (show MeasurableSet {y : ℝ | y ∈ Icc (0 : ℝ) 1} from measurableSet_Icc)]
  refine Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le ?_) _
  filter_upwards [hU] with x hx
  exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le hx))⟩

/-- The limit of `expImage`: `c` times the image of the Gamma distribution under `x ↦ e^{-x}`. -/
private noncomputable def gammaImage (ρ c : ℝ) : Measure ℝ :=
  ENNReal.ofReal c • (gammaMeasure ρ 1).map fun x => exp (-x)

private theorem isFiniteMeasure_gammaImage (hρ : 0 < ρ) : IsFiniteMeasure (gammaImage ρ c) := by
  have := isProbabilityMeasure_gammaMeasure hρ one_pos
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem integral_gammaMeasure_one (hρ : 0 < ρ) (φ : ℝ → ℝ) :
    ∫ x, φ x ∂gammaMeasure ρ 1
      = ∫ x in Ioi 0, x ^ (ρ - 1) * exp (-x) / Gamma ρ * φ x := by
  have hm : Measurable (gammaPDF ρ 1) := (measurable_gammaPDFReal ρ 1).ennreal_ofReal
  rw [gammaMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : 0 ≤ x
  · rw [indicator_of_mem (mem_Ici.mpr hx), gammaPDF_of_nonneg hx, smul_eq_mul,
      ENNReal.toReal_ofReal, one_rpow, one_mul]
    · ring
    · have := Gamma_pos_of_pos hρ
      positivity
  · rw [indicator_of_notMem (notMem_Ici.mpr (not_le.mp hx)), gammaPDF_of_neg (not_le.mp hx),
      ENNReal.toReal_zero, zero_smul]

private theorem integral_gammaImage (hρ : 0 < ρ) (hc : 0 ≤ c) {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ y, g y ∂gammaImage ρ c
      = c * ∫ x in Ioi 0, x ^ (ρ - 1) * exp (-x) / Gamma ρ * g (exp (-x)) := by
  rw [gammaImage, integral_smul_measure, integral_map (by fun_prop) hg.aestronglyMeasurable,
    ENNReal.toReal_ofReal hc, smul_eq_mul,
    integral_gammaMeasure_one hρ fun x => g (exp (-x))]

private theorem ae_gammaImage_mem : ∀ᵐ y ∂gammaImage ρ c, y ∈ Icc (0 : ℝ) 1 := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_map_iff (by fun_prop)
    (show MeasurableSet {y : ℝ | y ∈ Icc (0 : ℝ) 1} from measurableSet_Icc)]
  have h : ∀ᵐ x ∂gammaMeasure ρ 1, 0 ≤ x := by
    rw [gammaMeasure, ae_withDensity_iff
      (show Measurable (gammaPDF ρ 1) from (measurable_gammaPDFReal ρ 1).ennreal_ofReal)]
    refine ae_of_all _ fun x hx => ?_
    by_contra h
    exact hx (gammaPDF_of_neg (not_le.mp h))
  filter_upwards [h] with x hx
  exact ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr hx)⟩

/-- The moments of `expImage` converge to those of `gammaImage`. -/
private theorem tendsto_moment_expImage (hρ : 0 < ρ) (hc : 0 ≤ c)
    (h : Tendsto (fun s => s ^ ρ * ∫ x, exp (-(s * x)) ∂U) (𝓝[>] 0) (𝓝 c)) (k : ℕ) :
    Tendsto (fun s => ∫ y, y ^ k ∂expImage U ρ s) (𝓝[>] 0) (𝓝 (∫ y, y ^ k ∂gammaImage ρ c)) := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  have hlim : ∫ y, y ^ k ∂gammaImage ρ c = ((k : ℝ) + 1) ^ (-ρ) * c := by
    rw [integral_gammaImage hρ hc (g := fun y => y ^ k) (by fun_prop)]
    have h1 : ∫ x in Ioi 0, x ^ (ρ - 1) * exp (-x) / Gamma ρ * exp (-x) ^ k
        = (∫ x in Ioi 0, x ^ (ρ - 1) * exp (-((k + 1) * x))) / Gamma ρ := by
      rw [← integral_div]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
      have he : exp (-x) * exp (-x) ^ k = exp (-((k + 1) * x)) := by
        rw [← pow_succ', ← exp_natCast_mul]
        congr 1
        push_cast
        ring
      rw [← he]
      ring
    rw [h1, integral_rpow_mul_exp_neg_mul_Ioi hρ hk, mul_div_assoc,
      div_self (Gamma_pos_of_pos hρ).ne', mul_one, one_div, inv_rpow hk.le, rpow_neg hk.le,
      mul_comm]
  rw [hlim]
  have hscale : Tendsto (fun s : ℝ => (k + 1) * s) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun s : ℝ => (k + 1) * s) (𝓝 0) (𝓝 ((k + 1) * 0)) :=
        tendsto_id.const_mul _
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using mul_pos hk hs
  refine ((h.comp hscale).const_mul (((k : ℝ) + 1) ^ (-ρ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [integral_expImage hs (g := fun y => y ^ k) (by fun_prop), Function.comp_apply,
    mul_rpow hk.le hs.le, ← mul_assoc, ← mul_assoc, ← rpow_add hk, neg_add_cancel, rpow_zero,
    one_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← pow_succ', ← exp_natCast_mul]
  congr 1
  push_cast
  ring

/-- The integral of the limit measure over `[e⁻¹, 1]`, for a function that is `f z eᶻ` at
`e^{-z}`. -/
private theorem setIntegral_gammaImage (hρ : 0 < ρ) (hc : 0 ≤ c) {f g : ℝ → ℝ}
    (hg : Measurable g) (hgexp : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → g (exp (-z)) = f z * exp z) :
    ∫ y in Ici (exp (-1)), g y ∂gammaImage ρ c
      = c / Gamma (1 + ρ) * ∫ x in (0 : ℝ)..1, f x * (ρ * x ^ (ρ - 1)) := by
  rw [← integral_indicator measurableSet_Ici]
  rw [integral_gammaImage hρ hc (hg.indicator measurableSet_Ici)]
  have h1 : ∫ x in Ioi 0, x ^ (ρ - 1) * exp (-x) / Gamma ρ
        * (Ici (exp (-1))).indicator g (exp (-x))
      = ∫ x in Ioc 0 1, f x * x ^ (ρ - 1) / Gamma ρ := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)]
    · refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hmem : exp (-x) ∈ Ici (exp (-1)) := exp_le_exp.mpr (neg_le_neg hx.2)
      have he : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
      rw [indicator_of_mem hmem, hgexp x hx.1.le hx.2]
      linear_combination (f x * x ^ (ρ - 1) / Gamma ρ) * he
    · rintro x ⟨hx, hx'⟩
      have hmem : exp (-x) ∉ Ici (exp (-1)) := fun hle => by
        rw [mem_Ici, exp_le_exp, neg_le_neg_iff] at hle
        exact hx' ⟨hx, hle⟩
      rw [indicator_of_notMem hmem, mul_zero]
  have h2 : ∫ x in (0 : ℝ)..1, f x * (ρ * x ^ (ρ - 1))
      = ρ * ∫ x in Ioc 0 1, f x * x ^ (ρ - 1) := by
    rw [intervalIntegral.integral_of_le zero_le_one, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun x _ => by ring
  rw [h1, h2, integral_div, add_comm, Gamma_add_one hρ.ne']
  have := (Gamma_pos_of_pos hρ).ne'
  field_simp

/-- **Karamata's Tauberian theorem** with a weight: if `s^ρ Û(s) → c` for `s → 0+` with `ρ > 0`,
then `t^{-ρ} ∫_{[0,t]} f(x/t) U(dx) → (c/Γ(1+ρ)) ∫₀¹ f(x) ρ x^{ρ-1} dx` for every continuous
`f` on `[0, 1]`. -/
theorem tendsto_setIntegral_comp_div_of_tendsto_laplace (hρ : 0 < ρ) (hU : ∀ᵐ x ∂U, 0 ≤ x)
    (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => exp (-(s * x))) U)
    (h : Tendsto (fun s => s ^ ρ * ∫ x, exp (-(s * x)) ∂U) (𝓝[>] 0) (𝓝 c))
    (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (fun t => t ^ (-ρ) * ∫ x in Icc 0 t, f (x / t) ∂U) atTop
      (𝓝 (c / Gamma (1 + ρ) * ∫ x in (0 : ℝ)..1, f x * (ρ * x ^ (ρ - 1)))) := by
  have hc : 0 ≤ c := by
    refine ge_of_tendsto h ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact mul_nonneg (rpow_nonneg hs.le _) (integral_nonneg fun x => (exp_pos _).le)
  have := isFiniteMeasure_gammaImage (c := c) hρ
  -- the function of `y = e^{-x/t}` that reproduces `f (x/t)`
  set m : ℝ → ℝ := fun y => max y (exp (-1)) with hm
  set a : ℝ → ℝ := fun y => max 0 (-log (m y)) with ha
  set g : ℝ → ℝ := fun y => f (a y) / m y with hg
  have hm0 : ∀ y, 0 < m y := fun y => (exp_pos _).trans_le (le_max_right _ _)
  have ha01 : ∀ y, a y ∈ Icc (0 : ℝ) 1 := fun y => by
    refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    rw [neg_le, le_log_iff_exp_le (hm0 y)]
    exact le_max_right _ _
  have hmc : Continuous m := by rw [hm]; fun_prop
  have hac : Continuous a := by
    rw [ha]
    exact continuous_const.max (hmc.log fun y => (hm0 y).ne').neg
  have hgc : Continuous g :=
    (hf.comp_continuous hac ha01).div hmc fun y => (hm0 y).ne'
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (left_mem_Icc.mpr zero_le_one))
  have hgb : ∀ y, |g y| ≤ B / exp (-1) := fun y => by
    rw [hg, abs_div, abs_of_pos (hm0 y)]
    exact div_le_div₀ hB0 (hB _ (ha01 y)) (exp_pos _) (le_max_right _ _)
  have hgexp : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → g (exp (-z)) = f z * exp z := fun z hz0 hz1 => by
    have h1 : m (exp (-z)) = exp (-z) := max_eq_left (exp_le_exp.mpr (neg_le_neg hz1))
    have h2 : a (exp (-z)) = z := by
      simp only [ha, h1, log_exp, neg_neg]
      exact max_eq_right hz0
    simp only [hg, h1, h2]
    rw [exp_neg, div_inv_eq_mul]
  -- the atom of the limit
  have hatom : gammaImage ρ c {exp (-1)} = 0 := by
    have h1 : (fun x => exp (-x)) ⁻¹' {exp (-1)} = {(1 : ℝ)} := by
      ext x
      simp
    have h2 : gammaMeasure ρ 1 {1} = 0 :=
      withDensity_absolutelyContinuous _ _ (measure_singleton 1)
    rw [gammaImage, smul_apply, Measure.map_apply (by fun_prop) (measurableSet_singleton _), h1,
      h2, smul_zero]
  have hfin : ∀ᶠ s in 𝓝[>] (0 : ℝ), IsFiniteMeasure (expImage U ρ s) ∧
      ∀ᵐ y ∂expImage U ρ s, y ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact ⟨isFiniteMeasure_expImage (hint s hs), ae_expImage_mem hU hs⟩
  have hcont : ∀ φ : ℝ → ℝ, Continuous φ → (∃ C, ∀ x, |φ x| ≤ C) →
      Tendsto (fun s => ∫ y, φ y ∂expImage U ρ s) (𝓝[>] 0) (𝓝 (∫ y, φ y ∂gammaImage ρ c)) :=
    fun φ hφ _ => tendsto_integral_of_tendsto_moments hfin ae_gammaImage_mem
      (tendsto_moment_expImage hρ hc h) hφ.continuousOn
  have hIci := tendsto_setIntegral_Ici_of_tendsto_integral (hfin.mono fun _ hs => hs.1) hatom
    hcont hgc hgb
  -- the limit
  have hval : ∫ y in Ici (exp (-1)), g y ∂gammaImage ρ c
      = c / Gamma (1 + ρ) * ∫ x in (0 : ℝ)..1, f x * (ρ * x ^ (ρ - 1)) :=
    setIntegral_gammaImage hρ hc hgc.measurable hgexp
  rw [hval] at hIci
  have hinv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  refine (hIci.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hs : 0 < t⁻¹ := inv_pos.mpr ht
  rw [Function.comp_apply, ← integral_indicator measurableSet_Ici,
    integral_expImage hs (hgc.measurable.indicator measurableSet_Ici), inv_rpow ht.le,
    ← rpow_neg ht.le]
  congr 1
  rw [← integral_indicator measurableSet_Icc]
  refine integral_congr_ae ?_
  filter_upwards [hU] with x hx
  have hiff : exp (-(t⁻¹ * x)) ∈ Ici (exp (-1)) ↔ x ∈ Icc 0 t := by
    rw [mem_Ici, exp_le_exp, neg_le_neg_iff, inv_mul_le_one₀ ht, mem_Icc, and_iff_right hx]
  by_cases hxt : x ∈ Icc 0 t
  · have h0 : 0 ≤ t⁻¹ * x := mul_nonneg hs.le hx
    have h1 : t⁻¹ * x ≤ 1 := (inv_mul_le_one₀ ht).mpr hxt.2
    have he : exp (-(t⁻¹ * x)) * exp (t⁻¹ * x) = 1 := by
      rw [← exp_add, neg_add_cancel, exp_zero]
    rw [indicator_of_mem (hiff.mpr hxt), indicator_of_mem hxt, hgexp _ h0 h1,
      show x / t = t⁻¹ * x from div_eq_inv_mul x t]
    linear_combination (f (t⁻¹ * x)) * he
  · rw [indicator_of_notMem (mt hiff.mp hxt), indicator_of_notMem hxt, mul_zero]

/-- **Karamata's Tauberian theorem**: if `s^ρ Û(s) → c` for `s → 0+` with `ρ ≥ 0`, then
`U([0,t]) / t^ρ → c / Γ(1+ρ)`. -/
theorem tendsto_measureReal_Icc_div_rpow_of_tendsto_laplace (hρ : 0 ≤ ρ)
    (hU : ∀ᵐ x ∂U, 0 ≤ x) (hint : ∀ s : ℝ, 0 < s → Integrable (fun x => exp (-(s * x))) U)
    (h : Tendsto (fun s => s ^ ρ * ∫ x, exp (-(s * x)) ∂U) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t => U.real (Icc 0 t) / t ^ ρ) atTop (𝓝 (c / Gamma (1 + ρ))) := by
  rcases hρ.eq_or_lt with rfl | hρ
  · simp only [rpow_zero, one_mul] at h
    simp only [rpow_zero, div_one, add_zero, Gamma_one]
    have hfin : ∀ t, U (Icc 0 t) ≠ ∞ := fun t => (measure_Icc_lt_top_of_integrable_exp hint t).ne
    -- the total mass is at most `c`
    have hbound : ∀ t, U.real (Icc 0 t) ≤ c := fun t => by
      have h1 : Tendsto (fun s : ℝ => exp (-(s * t)) * U.real (Icc 0 t)) (𝓝[>] 0)
          (𝓝 (exp (-(0 * t)) * U.real (Icc 0 t))) :=
        (Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds
      rw [zero_mul, neg_zero, exp_zero, one_mul] at h1
      refine le_of_tendsto_of_tendsto h1 h ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      refine le_trans ?_ (setIntegral_le_integral (s := Icc 0 t) (hint s hs)
        (ae_of_all _ fun x => (exp_pos _).le))
      refine setIntegral_ge_of_const_le_real measurableSet_Icc (hfin t) (fun x hx => ?_)
        (hint s hs).integrableOn
      exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hx.2 hs.le))
    have hae : ∀ᵐ x ∂U, x ∈ ⋃ n : ℕ, Icc (0 : ℝ) n := by
      filter_upwards [hU] with x hx
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact mem_iUnion.mpr ⟨n, hx, hn⟩
    have htot : U univ ≤ ENNReal.ofReal c := by
      have hu : U (⋃ n : ℕ, Icc (0 : ℝ) n) = U univ :=
        measure_congr (eventuallyEqSet_univ.mpr hae)
      rw [← hu, Monotone.measure_iUnion fun _ _ hab => Icc_subset_Icc le_rfl (Nat.cast_le.mpr hab)]
      refine iSup_le fun n => ?_
      rw [← ofReal_measureReal (hfin n)]
      exact ENNReal.ofReal_le_ofReal (hbound n)
    have : IsFiniteMeasure U := ⟨htot.trans_lt ENNReal.ofReal_lt_top⟩
    have hc : c = U.real univ := by
      refine tendsto_nhds_unique h ?_
      have hone : U.real univ = ∫ _, (1 : ℝ) ∂U := by simp
      rw [hone]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
        (Eventually.of_forall fun s => by fun_prop) ?_ (integrable_const _)
        (ae_of_all _ fun x => ?_)
      · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        filter_upwards [hU] with x hx
        rw [norm_of_nonneg (exp_pos _).le, exp_le_one_iff, neg_nonpos]
        exact mul_nonneg hs.le hx
      · have : Tendsto (fun s : ℝ => exp (-(s * x))) (𝓝 0) (𝓝 (exp (-(0 * x)))) :=
          Continuous.tendsto (by fun_prop) _
        rw [zero_mul, neg_zero, exp_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
    have hmono : Monotone fun t : ℝ => Icc (0 : ℝ) t := fun _ _ hab => Icc_subset_Icc le_rfl hab
    have hlim := tendsto_measure_iUnion_atTop (μ := U) hmono
    have hun : U (⋃ t : ℝ, Icc (0 : ℝ) t) = U univ := by
      refine measure_congr (eventuallyEqSet_univ.mpr ?_)
      filter_upwards [hU] with x hx
      exact mem_iUnion.mpr ⟨x, hx, le_rfl⟩
    rw [hun] at hlim
    rw [hc]
    exact (ENNReal.tendsto_toReal (measure_ne_top U univ)).comp hlim
  · have h1 := tendsto_setIntegral_comp_div_of_tendsto_laplace hρ hU hint h
      (continuousOn_const (c := (1 : ℝ)))
    have h2 : ∫ x in (0 : ℝ)..1, (1 : ℝ) * (ρ * x ^ (ρ - 1)) = 1 := by
      simp only [one_mul]
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
        sub_add_cancel, one_rpow, zero_rpow hρ.ne', sub_zero, mul_one_div_cancel hρ.ne']
    rw [h2, mul_one] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [setIntegral_const, smul_eq_mul, mul_one, rpow_neg ht.le, inv_mul_eq_div]

end PhysicsMath.Mathematics
