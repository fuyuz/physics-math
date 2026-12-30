module

public import PhysicsMath.Mathematics.NewtonPotential
public import PhysicsMath.Mathematics.RetardedPotential

/-!
# The gradient of the Newtonian potential

`∂_i ∫ G(x - y) ρ(y) dy = ∫ (∂_i G)(x - y) ρ(y) dy` for a `C¹` function `ρ` with compact support:
the derivative may be taken of the singular kernel, because `∂_i G` is still locally integrable.
The proof goes through the regularized kernel. Pure analysis; no physical assumption is used.

## Main results
- `partialDeriv_newtonPotential_eq_integral`
- `integrable_partialDeriv_newtonKernel_sub_mul`
-/

@[expose] public section

open MeasureTheory Set Filter Metric
open scoped Topology ContDiff Real

namespace PhysicsMath.Mathematics

/-- Points of three-dimensional space. -/
local notation "ℝ³" => (Fin 3 → ℝ)

variable {ρ : ℝ³ → ℝ}

theorem abs_partialDeriv_newtonKernel_le_inv_sq (x : ℝ³) (i : Fin 3) :
    |partialDeriv i newtonKernel x| ≤ (4 * π)⁻¹ * (radius x ^ 2)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have h : ¬DifferentiableAt ℝ newtonKernel (0 : ℝ³) ∨ fderiv ℝ newtonKernel (0 : ℝ³) = 0 := by
      refine or_iff_not_imp_left.2 fun h => ?_
      have hmin : IsLocalMin newtonKernel (0 : ℝ³) := Eventually.of_forall fun y => by
        have h0 : newtonKernel (0 : ℝ³) = 0 := by simp [newtonKernel]
        rw [h0]
        exact newtonKernel_nonneg y
      exact hmin.fderiv_eq_zero
    have h0 : fderiv ℝ newtonKernel (0 : ℝ³) = 0 :=
      h.elim fderiv_zero_of_not_differentiableAt id
    simp [partialDeriv, h0]
  · rw [← mul_inv]
    exact abs_partialDeriv_newtonKernel_le hx i

theorem integrable_inv_radius_sq_mul {f : ℝ³ → ℝ} (hf : Continuous f) (hfs : HasCompactSupport f) :
    Integrable fun y => (radius y ^ 2)⁻¹ * f y := by
  simpa only [smul_eq_mul, mul_comm] using
    locallyIntegrable_inv_radius_sq.integrable_smul_left_of_hasCompactSupport hf hfs

theorem measurable_partialDeriv_newtonKernel (i : Fin 3) :
    Measurable (partialDeriv i newtonKernel) :=
  measurable_fderiv_apply_const ℝ _ _

/-- The derivative of the kernel against a continuous compactly supported function is
integrable. -/
theorem integrable_partialDeriv_newtonKernel_mul {f : ℝ³ → ℝ} (hf : Continuous f)
    (hfs : HasCompactSupport f) (i : Fin 3) :
    Integrable fun t => partialDeriv i newtonKernel t * f t := by
  refine ((integrable_inv_radius_sq_mul hf.norm hfs.norm).const_mul (4 * π)⁻¹).mono'
    ((measurable_partialDeriv_newtonKernel i).mul hf.measurable).aestronglyMeasurable
    (ae_of_all _ fun t => ?_)
  rw [norm_mul, Real.norm_eq_abs, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (abs_partialDeriv_newtonKernel_le_inv_sq t i) (norm_nonneg _)

theorem integrable_partialDeriv_newtonKernel_sub_mul (hρ : Continuous ρ) (hρs : HasCompactSupport ρ)
    (x : ℝ³) (i : Fin 3) : Integrable fun y => partialDeriv i newtonKernel (x - y) * ρ y := by
  have h := integrable_partialDeriv_newtonKernel_mul (f := fun t => ρ (x - t))
    (hρ.comp (continuous_const.sub continuous_id))
    (hρs.comp_homeomorph (Homeomorph.subLeft x)) i
  simpa only [sub_sub_cancel] using h.comp_sub_left x

/-- **The derivative of the potential is the integral of the derivative of the kernel.** -/
theorem partialDeriv_newtonPotential_eq_integral (hρ : ContDiff ℝ 1 ρ) (hρs : HasCompactSupport ρ)
    (x : ℝ³) (i : Fin 3) :
    partialDeriv i (newtonPotential ρ) x
      = ∫ y, partialDeriv i newtonKernel (x - y) * ρ y := by
  have hR : ∫ y, partialDeriv i newtonKernel (x - y) * ρ y
      = ∫ t, partialDeriv i newtonKernel t * ρ (x - t) := by
    rw [← integral_sub_left_eq_self
      (fun t => partialDeriv i newtonKernel t * ρ (x - t)) volume x]
    simp only [sub_sub_cancel]
  rw [partialDeriv_newtonPotential hρ hρs, newtonPotential_eq_integral, hR]
  set g : ℝ³ → ℝ := fun t => ρ (x - t) with hg
  have hgd : ContDiff ℝ 1 g := hρ.comp (contDiff_const.sub contDiff_id)
  have hgs : HasCompactSupport g := hρs.comp_homeomorph (Homeomorph.subLeft x)
  have hdg : ∀ t, partialDeriv i g t = -partialDeriv i ρ (x - t) := fun t =>
    partialDeriv_comp_const_sub (hρ.differentiable one_ne_zero) x t i
  have hdρc : Continuous fun t => partialDeriv i ρ (x - t) :=
    (continuous_partialDeriv hρ).comp (continuous_const.sub continuous_id)
  have hdρs : HasCompactSupport fun t => partialDeriv i ρ (x - t) :=
    (hasCompactSupport_partialDeriv hρs).comp_homeomorph (Homeomorph.subLeft x)
  -- integration by parts for the regularized kernel
  have key : ∀ ε : ℝ, 0 < ε → ∫ t, regKernel ε t * partialDeriv i ρ (x - t)
      = ∫ t, partialDeriv i (regKernel ε) t * g t := by
    intro ε hε
    have h := integral_mul_partialDeriv (f := regKernel ε) (contDiff_regKernel hε) hgd hgs i
    simp only [hdg, mul_neg, integral_neg, neg_inj] at h
    exact h
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hsq : ∀ t : ℝ³, t ≠ 0 →
      Tendsto (fun ε : ℝ => radiusSq t + ε ^ 2) (𝓝[>] 0) (𝓝 (radiusSq t)) := fun t _ =>
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  have h1 : Tendsto (fun ε => ∫ t, regKernel ε t * partialDeriv i ρ (x - t)) (𝓝[>] 0)
      (𝓝 (∫ t, newtonKernel t * partialDeriv i ρ (x - t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => newtonKernel t * ‖partialDeriv i ρ (x - t)‖) ?_ ?_ ?_ ?_
    · filter_upwards [hpos] with ε hε
      exact ((contDiff_regKernel (n := 0) hε).continuous.mul hdρc).aestronglyMeasurable
    · filter_upwards with ε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with t ht
      rw [norm_mul, Real.norm_of_nonneg (regKernel_nonneg ε t)]
      exact mul_le_mul_of_nonneg_right (regKernel_le_newtonKernel ε ht) (norm_nonneg _)
    · exact integrable_newtonKernel_mul hdρc.norm hdρs.norm
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with t ht
      rw [newtonKernel_eq]
      exact (((hsq t ht).rpow_const (Or.inl (radiusSq_pos ht).ne')).const_mul _).mul_const _
  have h2 : Tendsto (fun ε => ∫ t, partialDeriv i (regKernel ε) t * g t) (𝓝[>] 0)
      (𝓝 (∫ t, partialDeriv i newtonKernel t * g t)) := by
    have hd : ∀ ε : ℝ, 0 < ε → ∀ t : ℝ³, partialDeriv i (regKernel ε) t
        = -((4 * π)⁻¹ * t i * (radiusSq t + ε ^ 2) ^ (-(3 / 2) : ℝ)) := by
      intro ε hε t
      have hp := radiusSq_add_sq_pos hε t
      have hf : regKernel ε = fun y : ℝ³ => (4 * π)⁻¹ * (radiusSq y + ε ^ 2) ^ (-(1 / 2) : ℝ) :=
        rfl
      rw [hf, partialDeriv_const_mul _
          ((contDiffAt_radiusSq_add_rpow (n := 1) hp.ne').differentiableAt one_ne_zero),
        partialDeriv_radiusSq_add_rpow i hp.ne',
        show (-(1 / 2) : ℝ) - 1 = -(3 / 2) by norm_num]
      ring
    have h32 : ∀ t : ℝ³, t ≠ 0 → radiusSq t ^ (-(3 / 2) : ℝ) = (radius t ^ 3)⁻¹ := by
      intro t _
      rw [← radius_sq, ← Real.rpow_natCast (radius t) 2, ← Real.rpow_mul (radius_nonneg t),
        ← Real.rpow_natCast (radius t) 3, ← Real.rpow_neg (radius_nonneg t)]
      norm_num
    have hb : ∀ t : ℝ³, t ≠ 0 → (4 * π)⁻¹ * |t i| * radiusSq t ^ (-(3 / 2) : ℝ)
        ≤ (4 * π)⁻¹ * (radius t ^ 2)⁻¹ := by
      intro t ht
      have hr := radius_pos ht
      rw [h32 t ht, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity),
        one_mul, pow_succ' (radius t) 2]
      exact mul_le_mul_of_nonneg_right (abs_apply_le_radius t i) (sq_nonneg _)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => (4 * π)⁻¹ * ((radius t ^ 2)⁻¹ * ‖g t‖)) ?_ ?_ ?_ ?_
    · filter_upwards with ε
      exact ((measurable_fderiv_apply_const ℝ (regKernel ε) _).mul
        hgd.continuous.measurable).aestronglyMeasurable
    · filter_upwards [hpos] with ε hε
      filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with t ht
      rw [norm_mul, ← mul_assoc, hd ε hε, norm_neg, norm_mul, norm_mul,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (4 * π)⁻¹), Real.norm_eq_abs (t i),
        Real.norm_of_nonneg (Real.rpow_nonneg (radiusSq_add_sq_pos hε t).le _)]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ (hb t ht)) (norm_nonneg _)
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_nonpos (radiusSq_pos ht) (le_add_of_nonneg_right (sq_nonneg ε))
        (by norm_num)
    · exact (integrable_inv_radius_sq_mul hgd.continuous.norm hgs.norm).const_mul _
    · filter_upwards [Measure.ae_ne volume (0 : ℝ³)] with t ht
      have hlim : Tendsto (fun ε : ℝ => -((4 * π)⁻¹ * t i * (radiusSq t + ε ^ 2) ^ (-(3 / 2) : ℝ)))
          (𝓝[>] 0) (𝓝 (-((4 * π)⁻¹ * t i * radiusSq t ^ (-(3 / 2) : ℝ)))) :=
        (((hsq t ht).rpow_const (Or.inl (radiusSq_pos ht).ne')).const_mul _).neg
      have h0 : partialDeriv i newtonKernel t
          = -((4 * π)⁻¹ * t i * radiusSq t ^ (-(3 / 2) : ℝ)) := by
        rw [(partialDeriv_newtonKernel ht i).2, h32 t ht]
        ring
      rw [h0]
      refine (hlim.congr' ?_).mul_const _
      filter_upwards [hpos] with ε hε
      exact (hd ε hε t).symm
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [hpos] with ε hε
  exact (key ε hε).symm

end PhysicsMath.Mathematics
