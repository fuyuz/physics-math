module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import PhysicsMath.Mathematics.FermiDifferences
public import PhysicsMath.Mathematics.FermiMoments

/-!
# Derivatives of the difference of two Fermi functions under an integral

For a measurable function `g` of polynomial growth, the integral
`G(m, t) = ∫ g(E) (f((E - m)/t) - f((E - ν)/T)) dE` is strictly differentiable in `(m, t)` at
positive temperature, and its partial derivatives are the thermal moments of `g` of order zero and
one. Unlike `fermiIntegral`, `g` need not vanish below some point, because only the difference of
the two Fermi functions is integrated. Pure analysis; no physical assumption is used.

## Main results
- `integrable_mul_fermi_sub_of_growth`
- `hasStrictFDerivAt_integral_mul_fermi_sub`
- `tendsto_thermalMoment_one_div_of_bounded`: the moment of order one of a bounded function at low
  temperature, `∫ g(μ + Tx) x w = (π²/3) g'(μ) T + o(T)`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

variable {g : ℝ → ℝ}

private theorem isCutoffGrowth_indicator (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) {s : Set ℝ} (hs : MeasurableSet s)
    (hb : ∃ b : ℝ, ∀ x ∈ s, b ≤ x) : IsCutoffGrowth (s.indicator g) := by
  obtain ⟨C, p, h⟩ := hg
  obtain ⟨b, hb⟩ := hb
  refine ⟨hm.indicator hs, ⟨C, p, fun x => ?_⟩, b, fun x hx => ?_⟩
  · rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (h x)
  · exact indicator_of_notMem (fun hxs => (hb x hxs).not_gt hx) _

private theorem isCutoffGrowth_reflected (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) :
    IsCutoffGrowth ((Ioi 0).indicator fun x => g (-x)) := by
  obtain ⟨C, p, h⟩ := hg
  have hm' : Measurable fun x => g (-x) := hm.comp measurable_neg
  exact isCutoffGrowth_indicator hm'
    ⟨C, p, fun x => by simpa only [abs_neg] using h (-x)⟩ measurableSet_Ioi ⟨0, fun _ hx => hx.le⟩

/-- The integral of a difference of Fermi functions as four Fermi integrals: the part of `g`
above zero, and the part below zero after the reflection `E → -E`. -/
private theorem integral_mul_fermi_sub_eq (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (m ν : ℝ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 < T) :
    Integrable (fun E => g E * (fermi ((E - m) / t) - fermi ((E - ν) / T))) ∧
      ∫ E, g E * (fermi ((E - m) / t) - fermi ((E - ν) / T))
        = fermiIntegral ((Ici 0).indicator g) m t - fermiIntegral ((Ici 0).indicator g) ν T
          - (fermiIntegral ((Ioi 0).indicator fun x => g (-x)) (-m) t
            - fermiIntegral ((Ioi 0).indicator fun x => g (-x)) (-ν) T) := by
  have hp := isCutoffGrowth_indicator hm hg measurableSet_Ici ⟨0, fun _ hx => hx⟩
  have hn := isCutoffGrowth_reflected hm hg
  set gp := (Ici (0 : ℝ)).indicator g with hgp
  set gn := (Ioi (0 : ℝ)).indicator fun x => g (-x) with hgn
  have h1 := integrable_fermiIntegral hp m ht
  have h2 := integrable_fermiIntegral hp ν hT
  have h3 := integrable_fermiIntegral hn (-m) ht
  have h4 := integrable_fermiIntegral hn (-ν) hT
  have hpt : ∀ E, g E * (fermi ((E - m) / t) - fermi ((E - ν) / T))
      = (gp E * fermi ((E - m) / t) - gp E * fermi ((E - ν) / T))
        - (gn (-E) * fermi ((-E - -m) / t) - gn (-E) * fermi ((-E - -ν) / T)) := by
    intro E
    have e1 : (-E - -m) / t = -((E - m) / t) := by ring
    have e2 : (-E - -ν) / T = -((E - ν) / T) := by ring
    rw [e1, e2, fermi_neg, fermi_neg]
    by_cases hE : 0 ≤ E
    · have a : gp E = g E := indicator_of_mem (mem_Ici.2 hE) _
      have b : gn (-E) = 0 := indicator_of_notMem (by simpa using hE) _
      rw [a, b]
      ring
    · have a : gp E = 0 := indicator_of_notMem (by simpa using hE) _
      have b : gn (-E) = g E := by
        rw [hgn, indicator_of_mem (by simpa using hE), neg_neg]
      rw [a, b]
      ring
  have i1 : Integrable fun E => gp E * fermi ((E - m) / t) - gp E * fermi ((E - ν) / T) :=
    h1.sub h2
  have i2 : Integrable fun E =>
      gn (-E) * fermi ((-E - -m) / t) - gn (-E) * fermi ((-E - -ν) / T) :=
    h3.comp_neg.sub h4.comp_neg
  refine ⟨(i1.sub i2).congr (ae_of_all _ fun E => (hpt E).symm), ?_⟩
  rw [integral_congr_ae (ae_of_all _ hpt), integral_sub i1 i2,
    integral_neg_eq_self (fun E => gn E * fermi ((E - -m) / t) - gn E * fermi ((E - -ν) / T)),
    integral_sub h1 h2, integral_sub h3 h4]
  simp only [fermiIntegral]

/-- The integrand is integrable. -/
theorem integrable_mul_fermi_sub_of_growth (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (m ν : ℝ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 < T) : Integrable fun E => g E * (fermi ((E - m) / t) - fermi ((E - ν) / T)) :=
  (integral_mul_fermi_sub_eq hm hg m ν ht hT).1

/-- A moment of the reflected part is the moment of the part of `g` below zero. -/
private theorem thermalMoment_reflected (g : ℝ → ℝ) (j : ℕ) (m t : ℝ) :
    thermalMoment ((Ioi 0).indicator fun x => g (-x)) j (-m) t
      = (-1) ^ j * thermalMoment ((Iio 0).indicator g) j m t := by
  rw [thermalMoment, thermalMoment, ← integral_const_mul, ← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have e : -m + t * -x = -(m + t * x) := by ring
  have i : (Ioi (0 : ℝ)).indicator (fun y => g (-y)) (-(m + t * x))
      = (Iio 0).indicator g (m + t * x) := by
    by_cases h : m + t * x < 0
    · rw [indicator_of_mem (mem_Ioi.2 (neg_pos.2 h)), indicator_of_mem (mem_Iio.2 h), neg_neg]
    · rw [indicator_of_notMem (show -(m + t * x) ∉ Ioi (0 : ℝ) from fun h' => h (neg_pos.1 h')),
        indicator_of_notMem (show m + t * x ∉ Iio (0 : ℝ) from h)]
  simp only [e, i, fermiWeight_neg, neg_pow x]
  ring

private theorem thermalMoment_add (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (j : ℕ) (m t : ℝ) :
    thermalMoment ((Ici 0).indicator g) j m t + thermalMoment ((Iio 0).indicator g) j m t
      = thermalMoment g j m t := by
  have h : ∀ s : Set ℝ, MeasurableSet s →
      Integrable fun x => s.indicator g (m + t * x) * (x ^ j * fermiWeight x) := by
    intro s hs
    obtain ⟨C, p, h⟩ := hg
    refine integrable_thermalMoment (hm.indicator hs) ⟨C, p, fun x => ?_⟩ j m t
    rw [← Real.norm_eq_abs]
    exact (norm_indicator_le_norm_self _ _).trans (h x)
  rw [thermalMoment, thermalMoment, thermalMoment,
    ← integral_add (h _ measurableSet_Ici) (h _ measurableSet_Iio)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [← add_mul, ← compl_Ici, indicator_self_add_compl_apply]

/-- The derivative with respect to the chemical potential is the moment of order zero. -/
theorem hasDerivAt_integral_mul_fermi_sub_chemicalPotential (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (m ν : ℝ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 < T) :
    HasDerivAt (fun m => ∫ E, g E * (fermi ((E - m) / t) - fermi ((E - ν) / T)))
      (thermalMoment g 0 m t) m := by
  have hp := isCutoffGrowth_indicator hm hg measurableSet_Ici ⟨0, fun _ hx => hx⟩
  have hn := isCutoffGrowth_reflected hm hg
  have h1 := (hasDerivAt_fermiIntegral_chemicalPotential hp m ht).sub_const
    (fermiIntegral ((Ici 0).indicator g) ν T)
  have h2 := ((hasDerivAt_fermiIntegral_chemicalPotential hn (-m) ht).comp m
    (hasDerivAt_neg m)).sub_const
      (fermiIntegral ((Ioi 0).indicator fun x => g (-x)) (-ν) T)
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun m => (integral_mul_fermi_sub_eq hm hg m ν ht hT).2)
  rw [thermalMoment_reflected, pow_zero, one_mul, mul_neg_one, sub_neg_eq_add,
    thermalMoment_add hm hg]

/-- The derivative with respect to the temperature is the moment of order one. -/
theorem hasDerivAt_integral_mul_fermi_sub_temperature (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (m ν : ℝ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 < T) :
    HasDerivAt (fun t => ∫ E, g E * (fermi ((E - m) / t) - fermi ((E - ν) / T)))
      (thermalMoment g 1 m t) t := by
  have hp := isCutoffGrowth_indicator hm hg measurableSet_Ici ⟨0, fun _ hx => hx⟩
  have hn := isCutoffGrowth_reflected hm hg
  have h1 := (hasDerivAt_fermiIntegral_temperature hp m ht).sub_const
    (fermiIntegral ((Ici 0).indicator g) ν T)
  have h2 := (hasDerivAt_fermiIntegral_temperature hn (-m) ht).sub_const
    (fermiIntegral ((Ioi 0).indicator fun x => g (-x)) (-ν) T)
  refine ((h1.sub h2).congr_deriv ?_).congr_of_eventuallyEq ?_
  · rw [thermalMoment_reflected, pow_one, neg_one_mul, sub_neg_eq_add, thermalMoment_add hm hg]
  · filter_upwards [eventually_gt_nhds ht] with s hs
    exact (integral_mul_fermi_sub_eq hm hg m ν hs hT).2

/-- **The integral of a difference of Fermi functions is strictly differentiable** in the chemical
potential and the temperature of one of them. -/
theorem hasStrictFDerivAt_integral_mul_fermi_sub (hm : Measurable g)
    (hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p) (m ν : ℝ) {t T : ℝ} (ht : 0 < t)
    (hT : 0 < T) :
    HasStrictFDerivAt (fun q : ℝ × ℝ => ∫ E, g E * (fermi ((E - q.1) / q.2)
        - fermi ((E - ν) / T)))
      (thermalMoment g 0 m t • ContinuousLinearMap.fst ℝ ℝ ℝ
        + thermalMoment g 1 m t • ContinuousLinearMap.snd ℝ ℝ ℝ) (m, t) := by
  set L : ℝ →L[ℝ] (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.toSpanSingletonCLE.toContinuousLinearMap
  have near : ∀ᶠ q : ℝ × ℝ in 𝓝 (m, t), 0 < q.2 :=
    continuousAt_snd.eventually (eventually_gt_nhds ht)
  have hc : ∀ j, ContinuousAt (fun q : ℝ × ℝ => L (thermalMoment g j q.1 q.2)) (m, t) :=
    fun j => L.continuous.continuousAt.comp (continuousAt_thermalMoment hm hg j m ht)
  have key := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := (m, t))
    (f := fun m t => ∫ E, g E * (fermi ((E - m) / t) - fermi ((E - ν) / T)))
    (f₁ := fun m t => L (thermalMoment g 0 m t)) (f₂ := fun m t => L (thermalMoment g 1 m t))
    (near.mono fun q hq =>
      (hasDerivAt_integral_mul_fermi_sub_chemicalPotential hm hg q.1 ν hq hT).hasFDerivAt)
    (near.mono fun q hq =>
      (hasDerivAt_integral_mul_fermi_sub_temperature hm hg q.1 ν hq hT).hasFDerivAt)
    (hc 0) (hc 1)
  refine key.congr_fderiv (ContinuousLinearMap.ext fun x => ?_)
  simp [L, Function.HasUncurry.uncurry, mul_comm]

/-- **The moment of order one of a bounded function at low temperature**:
`∫ g(μ + Tx) x w = (π²/3) g'(μ) T + o(T)`. -/
theorem tendsto_thermalMoment_one_div_of_bounded (hm : Measurable g) {M : ℝ}
    (hb : ∀ x, |g x| ≤ M) {μ g' : ℝ} (hd : HasDerivAt g g' μ) :
    Tendsto (fun T => thermalMoment g 1 μ T / T) (𝓝[>] 0) (𝓝 (π ^ 2 / 3 * g')) := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hb 0)
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 ≤ C ∧ ∀ h, |g (μ + h) - g μ| ≤ C * |h| := by
    have near : ∀ᶠ h in 𝓝 (0 : ℝ), |g (μ + h) - g μ - h * g'| ≤ 1 * |h| := by
      simpa only [Real.norm_eq_abs, smul_eq_mul] using
        (hasDerivAt_iff_isLittleO_nhds_zero.1 hd).def one_pos
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.1 near
    have h2 : 0 ≤ 2 * M / δ := by positivity
    refine ⟨|g'| + 1 + 2 * M / δ, by positivity, fun x => ?_⟩
    rcases lt_or_ge |x| δ with hx | hx
    · have h1 := h (show dist x 0 < δ by simpa using hx)
      have h3 := abs_add_le (g (μ + x) - g μ - x * g') (x * g')
      rw [sub_add_cancel, abs_mul x g'] at h3
      nlinarith [mul_nonneg h2 (abs_nonneg x)]
    · have h1 : |g (μ + x) - g μ| ≤ 2 * M :=
        (abs_sub _ _).trans (by linarith [hb (μ + x), hb μ])
      have h3 : 2 * M ≤ 2 * M / δ * |x| := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
      nlinarith [abs_nonneg g', abs_nonneg x]
  have hg : ∃ (C : ℝ) (p : ℕ), ∀ x, |g x| ≤ C * (1 + |x|) ^ p := ⟨M, 0, by simpa using hb⟩
  have eq : ∀ T : ℝ, thermalMoment g 1 μ T / T
      = ∫ x, (g (μ + T * x) - g μ) / T * (x * fermiWeight x) := by
    intro T
    have h1 : Integrable fun x => g (μ + T * x) * (x * fermiWeight x) := by
      simpa only [pow_one] using integrable_thermalMoment hm hg 1 μ T
    have h2 : Integrable fun x => g μ * (x * fermiWeight x) := by
      simpa only [pow_one] using (integrable_pow_mul_fermiWeight 1).const_mul (g μ)
    have h3 : ∫ x, (g (μ + T * x) - g μ) * (x * fermiWeight x) = thermalMoment g 1 μ T := by
      simp only [sub_mul]
      rw [integral_sub h1 h2, integral_const_mul, integral_id_mul_fermiWeight, mul_zero,
        sub_zero, thermalMoment]
      simp only [pow_one]
    rw [← h3, ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  have value : ∫ x, g' * x * (x * fermiWeight x) = π ^ 2 / 3 * g' := by
    rw [mul_comm _ g', ← integral_sq_mul_fermiWeight, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by ring)
  simp only [eq]
  rw [← value]
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => C * (x ^ 2 * fermiWeight x)) (Eventually.of_forall fun T => ?_) ?_
    ((integrable_pow_mul_fermiWeight 2).const_mul C) (ae_of_all _ fun x => ?_)
  · have hw := continuous_fermiWeight.measurable
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · filter_upwards [self_mem_nhdsWithin] with T (hT : 0 < T)
    refine ae_of_all _ fun x => ?_
    have h : |(g (μ + T * x) - g μ) / T| ≤ C * |x| := by
      rw [abs_div, abs_of_pos hT, div_le_iff₀ hT]
      refine (hC _).trans_eq ?_
      rw [abs_mul, abs_of_pos hT]
      ring
    rw [Real.norm_eq_abs, abs_mul, abs_mul x, abs_of_pos (fermiWeight_pos x)]
    refine (mul_le_mul_of_nonneg_right h (mul_nonneg (abs_nonneg _)
      (fermiWeight_pos _).le)).trans_eq ?_
    rw [← sq_abs x]
    ring
  · refine Tendsto.mul_const _ ?_
    have h : HasDerivAt (fun T => g (μ + T * x)) (g' * x) 0 := by
      refine HasDerivAt.comp (h := fun T => μ + T * x) (0 : ℝ) ?_ ?_
      · simpa using hd
      · simpa using ((hasDerivAt_id (0 : ℝ)).mul_const x).const_add μ
    refine h.tendsto_slope_zero_right.congr fun T => ?_
    rw [zero_add, zero_mul, add_zero, smul_eq_mul, inv_mul_eq_div]

end PhysicsMath.Mathematics
