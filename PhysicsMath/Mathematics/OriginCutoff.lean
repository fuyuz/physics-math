module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import PhysicsMath.Mathematics.RadialLaplacianPointwise

/-!
# A cut-off at the origin

`originCutoff ε x` vanishes for `|x| ≤ ε`, is `1` for `|x| ≥ 2 ε`, and its partial derivatives are
bounded by `C/|x|` uniformly in `ε`. It is used to extend integrations by parts over a singularity
at the origin.

## Main results
- `tendsto_originCutoff`, `exists_abs_partialDeriv_originCutoff_le`
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

theorem exists_abs_deriv_smoothTransition_le :
    ∃ C, ∀ t, |deriv Real.smoothTransition t| ≤ C := by
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hc.continuousOn
  refine ⟨max C 0, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  · exact (hC t ht).trans (le_max_left _ _)
  have h : deriv Real.smoothTransition t = 0 := by
    rcases not_and_or.1 ht with h | h
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (not_le.1 h)] with x hx
          using Real.smoothTransition.zero_of_nonpos (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
    · have he : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (not_le.1 h)] with x hx
          using Real.smoothTransition.one_of_one_le (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
  rw [h, abs_zero]
  exact le_max_right _ _

/-- The cut-off at the origin: `0` for `r ≤ ε`, `1` for `r ≥ 2 ε`. -/
noncomputable def originCutoff (ε : ℝ) (y : Fin d → ℝ) : ℝ :=
  Real.smoothTransition (radius y / ε - 1)

theorem originCutoff_eventuallyEq_zero {ε : ℝ} (hε : 0 < ε) :
    originCutoff (d := d) ε =ᶠ[𝓝 0] 0 := by
  have h : ∀ᶠ y : Fin d → ℝ in 𝓝 0, radius y < ε :=
    continuous_radius.continuousAt.eventually_lt_const (by rwa [radius_zero])
  filter_upwards [h] with y hy
  exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 ((div_le_one hε).2 hy.le))

theorem hasFDerivAt_originCutoff {ε : ℝ} {y : Fin d → ℝ} (hy : y ≠ 0) :
    HasFDerivAt (originCutoff ε) ((deriv Real.smoothTransition (radius y / ε - 1) * ε⁻¹) •
      fderiv ℝ radius y) y := by
  have h1 : HasDerivAt (fun r => Real.smoothTransition (r / ε - 1))
      (deriv Real.smoothTransition (radius y / ε - 1) * ε⁻¹) (radius y) := by
    have h2 : HasDerivAt (fun r : ℝ => r / ε - 1) ε⁻¹ (radius y) := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id (radius y)).mul_const ε⁻¹).sub_const 1
    exact (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
      ).comp (radius y) h2
  exact h1.comp_hasFDerivAt y (hasFDerivAt_radius hy).differentiableAt.hasFDerivAt

theorem contDiff_originCutoff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ 1 (originCutoff (d := d) ε) := by
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  rcases eq_or_ne y 0 with rfl | hy
  · exact contDiffAt_const.congr_of_eventuallyEq (originCutoff_eventuallyEq_zero hε)
  have h : ContDiffAt ℝ 1 (radius (d := d)) y :=
    contDiff_radiusSq.contDiffAt.sqrt (radiusSq_pos hy).ne'
  exact (Real.smoothTransition.contDiff (n := 1)).contDiffAt.comp y
    ((h.div_const ε).sub contDiffAt_const)

theorem tendsto_originCutoff {ε : ℕ → ℝ} (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0))
    {y : Fin d → ℝ} (hy : y ≠ 0) :
    ∀ᶠ n in atTop, originCutoff (ε n) y = 1 ∧ ∀ i, partialDeriv i (originCutoff (ε n)) y = 0 := by
  have hr := radius_pos hy
  filter_upwards [hε.eventually_lt_const (show (0 : ℝ) < radius y / 3 by positivity)] with n hn
  have h1 : 1 < radius y / ε n - 1 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀ (hε0 n)]
    linarith
  refine ⟨Real.smoothTransition.one_of_one_le h1.le, fun i => ?_⟩
  have h2 : deriv Real.smoothTransition (radius y / ε n - 1) = 0 := by
    have he : Real.smoothTransition =ᶠ[𝓝 (radius y / ε n - 1)] fun _ => 1 := by
      filter_upwards [Ioi_mem_nhds h1] with x hx
        using Real.smoothTransition.one_of_one_le (le_of_lt hx)
    rw [he.deriv_eq, deriv_const]
  rw [partialDeriv, (hasFDerivAt_originCutoff hy).fderiv, h2, zero_mul, zero_smul,
    _root_.zero_apply]

/-- `|∂ᵢ χ_ε| ≤ C/r`, uniformly in `ε`. -/
theorem exists_abs_partialDeriv_originCutoff_le :
    ∃ C, 0 ≤ C ∧ ∀ ε, 0 < ε → ∀ y : Fin d → ℝ, y ≠ 0 → ∀ i,
      |partialDeriv i (originCutoff ε) y| ≤ C / radius y := by
  obtain ⟨C, hC⟩ := exists_abs_deriv_smoothTransition_le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ⟨2 * C, by positivity, fun ε hε y hy i => ?_⟩
  have hr := radius_pos hy
  have hi : partialDeriv i (radius (d := d)) y = y i / radius y := by
    have h := partialDeriv_comp_radius (u := id) (a := 1) hy (hasDerivAt_id _) i
    rwa [one_mul] at h
  have h1 : partialDeriv i (originCutoff ε) y
      = deriv Real.smoothTransition (radius y / ε - 1) * ε⁻¹ * (y i / radius y) := by
    rw [← hi, partialDeriv, (hasFDerivAt_originCutoff hy).fderiv, _root_.smul_apply, smul_eq_mul,
      partialDeriv]
  by_cases h : radius y ≤ 2 * ε
  · have h2 : ε⁻¹ ≤ 2 / radius y := by
      rw [inv_eq_one_div, div_le_div_iff₀ hε hr]
      linarith
    have h3 : |y i / radius y| ≤ 1 := by
      rw [abs_div, abs_of_pos hr]
      exact div_le_one_of_le₀ (abs_apply_le_radius y i) hr.le
    rw [h1, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hε), mul_comm 2 C, mul_div_assoc]
    refine (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (inv_pos.2 hε).le) h3).trans ?_
    exact mul_le_mul (hC _) h2 (inv_pos.2 hε).le hC0
  · have h2 : deriv Real.smoothTransition (radius y / ε - 1) = 0 := by
      have h3 : 1 < radius y / ε - 1 := by
        rw [lt_sub_iff_add_lt, lt_div_iff₀ hε]
        linarith
      have he : Real.smoothTransition =ᶠ[𝓝 (radius y / ε - 1)] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds h3] with x hx
          using Real.smoothTransition.one_of_one_le (le_of_lt hx)
      rw [he.deriv_eq, deriv_const]
    rw [h1, h2, zero_mul, zero_mul, abs_zero]
    positivity

section Limits

open MeasureTheory Complex

variable [NeZero d] {ε : ℕ → ℝ}

/-- `∫ χ_ε f → ∫ f` for an integrable `f`. -/
theorem tendsto_integral_originCutoff_mul {f : (Fin d → ℝ) → ℂ} (hf : Integrable f)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) :
    (∀ n, Integrable fun y => (originCutoff (ε n) y : ℂ) * f y)
      ∧ Tendsto (fun n => ∫ y, (originCutoff (ε n) y : ℂ) * f y) atTop (𝓝 (∫ y, f y)) := by
  have hm : ∀ n, AEStronglyMeasurable (fun y => (originCutoff (d := d) (ε n) y : ℂ)) volume :=
    fun n => (continuous_ofReal.comp (contDiff_originCutoff (hε0 n)).continuous
      ).aestronglyMeasurable
  have hb : ∀ n (y : Fin d → ℝ), ‖(originCutoff (ε n) y : ℂ)‖ ≤ 1 := fun n y => by
    have h1 : 0 ≤ originCutoff (ε n) y := Real.smoothTransition.nonneg _
    rw [Complex.norm_real, Real.norm_of_nonneg h1]
    exact Real.smoothTransition.le_one _
  refine ⟨fun n => hf.bdd_mul (hm n) (Eventually.of_forall (hb n)),
    tendsto_integral_of_dominated_convergence (fun y => ‖f y‖)
      (fun n => (hm n).mul hf.aestronglyMeasurable) hf.norm
      (fun n => Eventually.of_forall fun y => ?_) ?_⟩
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hb n y)
  · filter_upwards [volume.ae_ne (0 : Fin d → ℝ)] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_originCutoff hε0 hε hy] with n hn
    rw [hn.1, ofReal_one, one_mul]

/-- The commutator term of the cut-off disappears: `∫ ∂ᵢχ_ε g → 0` if `|g|/r` is integrable. -/
theorem tendsto_integral_partialDeriv_originCutoff_mul {g : (Fin d → ℝ) → ℂ}
    (hg : AEStronglyMeasurable g volume) (hgi : Integrable fun y => ‖g y‖ / radius y)
    (hε0 : ∀ n, 0 < ε n) (hε : Tendsto ε atTop (𝓝 0)) (i : Fin d) :
    (∀ n, Integrable fun y => (partialDeriv i (originCutoff (ε n)) y : ℝ) * g y)
      ∧ Tendsto (fun n => ∫ y, (partialDeriv i (originCutoff (ε n)) y : ℝ) * g y) atTop
        (𝓝 0) := by
  obtain ⟨C, -, hC⟩ := exists_abs_partialDeriv_originCutoff_le (d := d)
  have hm : ∀ n, AEStronglyMeasurable
      (fun y => (partialDeriv i (originCutoff (ε n)) y : ℝ) * g y) volume := fun n =>
    (continuous_ofReal.comp (continuous_partialDeriv
      (contDiff_originCutoff (hε0 n)))).aestronglyMeasurable.mul hg
  have hb : ∀ n, ∀ᵐ y : Fin d → ℝ, ‖(partialDeriv i (originCutoff (ε n)) y : ℝ) * g y‖
      ≤ C * (‖g y‖ / radius y) := by
    intro n
    filter_upwards [volume.ae_ne (0 : Fin d → ℝ)] with y hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (hC _ (hε0 n) y hy i) (norm_nonneg _)).trans_eq ?_
    ring
  refine ⟨fun n => (hgi.const_mul C).mono' (hm n) (hb n), ?_⟩
  have h := tendsto_integral_of_dominated_convergence _ (f := fun _ => (0 : ℂ)) hm
    (hgi.const_mul C) hb (by
      filter_upwards [volume.ae_ne (0 : Fin d → ℝ)] with y hy
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_originCutoff hε0 hε hy] with n hn
      rw [hn.2 i, ofReal_zero, zero_mul])
  rwa [integral_zero] at h

end Limits

end PhysicsMath.Mathematics
