module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import PhysicsMath.Mathematics.WienerIntegral

/-!
# Time integrals of Brownian motion with a weight

For an integrable weight `f` on `[0, t]` the integral `∫₀ᵗ f s W s ds` of a path of Brownian motion
is a centred Gaussian variable with the variance `∫₀ᵗ F²`, where `F s = ∫ₛᵗ f`. Formally this is
integration by parts, `∫ f W = ∫ F dW`; for a continuous weight it is the integral of
`WienerIntegral.lean`, and the general case follows by approximation. Pure mathematics; no physical
assumption is used.

## Main results
- `hasLaw_integral_mul_brownian`

## References
- P. Mörters, Y. Peres, *Brownian Motion*, §7.1
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set intervalIntegral
open scoped NNReal Topology BoundedContinuousFunction

namespace PhysicsMath.Mathematics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **`∫₀ᵗ f s W s ds` is Gaussian** with mean `0` and variance `∫₀ᵗ (∫ₛᵗ f)² ds`. -/
theorem hasLaw_integral_mul_brownian {W : ℝ≥0 → Ω → ℝ} (hW : IsPreBrownianReal W P)
    (hc : ∀ ω, Continuous (W · ω)) (h0 : ∀ ω, W 0 ω = 0) {f : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hf : IntervalIntegrable f volume 0 t) :
    HasLaw (fun ω => ∫ s in 0..t, f s * path W ω s)
      (gaussianReal 0 (∫ s in 0..t, (∫ u in s..t, f u) ^ 2).toNNReal) P := by
  have : IsProbabilityMeasure P := hW.isGaussianProcess.isProbabilityMeasure
  have hfi : Integrable f (volume.restrict (Ioc 0 t)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).1 hf
  -- continuous approximations of the weight
  have happ : ∀ n : ℕ, ∃ g : ℝ →ᵇ ℝ, (∫ x in Ioc 0 t, ‖f x - g x‖) ≤ 1 / (n + 1)
      ∧ Integrable g (volume.restrict (Ioc 0 t)) := fun n =>
    hfi.exists_boundedContinuous_integral_sub_le (by positivity)
  choose g hg hgi using happ
  have hgii : ∀ n x y, IntervalIntegrable (g n) volume x y := fun n x y =>
    (g n).continuous.intervalIntegrable x y
  set ε : ℕ → ℝ := fun n => ∫ x in 0..t, ‖f x - g n x‖ with hε
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    refine squeeze_zero (fun n => integral_nonneg ht fun _ _ => norm_nonneg _) (fun n => ?_)
      tendsto_one_div_add_atTop_nhds_zero_nat
    rw [hε]
    simp only [integral_of_le ht]
    exact hg n
  set F : ℝ → ℝ := fun s => ∫ u in s..t, f u with hF
  set G : ℕ → ℝ → ℝ := fun n s => ∫ u in s..t, g n u with hG
  have hclose : ∀ n, ∀ s ∈ Icc 0 t, |G n s - F s| ≤ ε n := by
    intro n s hs
    have hsub : uIcc s t ⊆ uIcc 0 t := by
      rw [uIcc_of_le hs.2, uIcc_of_le ht]
      exact Icc_subset_Icc_left hs.1
    have hfs := hf.mono_set hsub
    have hd : IntervalIntegrable (fun x => ‖f x - g n x‖) volume 0 t := (hf.sub (hgii n 0 t)).norm
    rw [hF, hG, ← Real.norm_eq_abs]
    simp only
    rw [← integral_sub (hgii n s t) hfs]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.2).trans ?_
    simp only [norm_sub_rev (g n _)]
    exact integral_mono_interval hs.1 hs.2 le_rfl (ae_of_all _ fun _ => norm_nonneg _) hd
  -- the integrals with the continuous weights
  have hlaw : ∀ n, HasLaw (fun ω => ∫ s in 0..t, g n s * path W ω s)
      (gaussianReal 0 (∫ s in 0..t, G n s ^ 2).toNNReal) P := by
    intro n
    have hd : ∀ s, HasDerivAt (G n) (-(g n s)) s := fun s =>
      integral_hasDerivAt_left (hgii n s t)
        (g n).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
        (g n).continuous.continuousAt
    have h := hasLaw_wienerIntegral hW hc h0 hd (g n).continuous.neg ht
    have e : (fun ω => wienerIntegral (G n) (fun s => -(g n s)) (path W ω) t)
        = fun ω => ∫ s in 0..t, g n s * path W ω s := by
      funext ω
      simp [wienerIntegral, hG, intervalIntegral.integral_neg]
    rwa [e] at h
  have hFc : ContinuousOn F (Icc 0 t) := by
    have h := continuousOn_primitive_interval_left (μ := volume) (f := f) (a := 0) (b := t)
      (by rwa [uIcc_of_le ht, integrableOn_Icc_iff_integrableOn_Ioc])
    rwa [uIcc_of_le ht] at h
  refine hasLaw_gaussianReal_of_tendsto hlaw (ae_of_all _ fun ω => ?_)
    (tendsto_real_toNNReal ?_)
  · have hw : Continuous (path W ω) := continuous_path (hc ω)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 t) hw.continuousOn
    have hfw : IntervalIntegrable (fun s => f s * path W ω s) volume 0 t :=
      hf.mul_continuousOn hw.continuousOn
    have hgw : ∀ n, IntervalIntegrable (fun s => g n s * path W ω s) volume 0 t := fun n =>
      ((g n).continuous.mul hw).intervalIntegrable _ _
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim := hε0.const_mul M
    rw [mul_zero] at hlim
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hlim
    rw [← integral_sub (hgw n) hfw, hε, ← intervalIntegral.integral_const_mul]
    refine norm_integral_le_of_norm_le ht (ae_of_all _ fun s hs => ?_)
      ((hf.sub (hgii n 0 t)).norm.const_mul M)
    rw [← sub_mul, norm_mul, mul_comm, norm_sub_rev (g n s)]
    exact mul_le_mul_of_nonneg_right (hM s (Ioc_subset_Icc_self hs)) (norm_nonneg _)
  · obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hFc
    obtain ⟨E, hE⟩ := hε0.bddAbove_range
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => (C + E) ^ 2)
      (Eventually.of_forall fun n => ?_) (Eventually.of_forall fun n => ae_of_all _ fun s hs => ?_)
      intervalIntegrable_const (ae_of_all _ fun s hs => ?_)
    · have hGc : Continuous (G n) := by
        refine (continuous_primitive (hgii n) t).neg.congr fun s => ?_
        rw [hG, Pi.neg_apply, integral_symm s, neg_neg]
      exact (hGc.pow 2).aestronglyMeasurable
    · rw [uIoc_of_le ht] at hs
      have hs' := Ioc_subset_Icc_self hs
      have h1 := hC s hs'
      rw [Real.norm_eq_abs] at h1
      have h2 : ε n ≤ E := hE (mem_range_self n)
      have h3 : |G n s| ≤ C + E := by
        have h4 := abs_sub_abs_le_abs_sub (G n s) (F s)
        linarith [hclose n s hs']
      rw [norm_pow, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    · rw [uIoc_of_le ht] at hs
      refine Tendsto.pow ?_ 2
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _)
        (fun n => hclose n s (Ioc_subset_Icc_self hs)) hε0

end PhysicsMath.Mathematics
