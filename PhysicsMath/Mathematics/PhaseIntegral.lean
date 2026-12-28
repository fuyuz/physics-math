module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Superpositions of plane waves

The function `p ↦ ∫ e^{i k(ξ) p} c(ξ) dμ(ξ)`, a superposition of the plane waves with the wave
covectors `k(ξ)`, is smooth if all moments `‖k‖ⁿ ‖c‖` are integrable, and may be differentiated
under the integral. Pure mathematics; no physical assumption is used.

## Main definitions
- `phaseIntegral μ k c`

## Main results
- `hasDerivAt_phaseIntegral_line`: directional derivatives
- `contDiff_phaseIntegral`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

universe u v

variable {α : Type v} [MeasurableSpace α] {μ : Measure α}
  {P F : Type u} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The superposition `∫ e^{i k(ξ) p} c(ξ) dμ(ξ)` of plane waves. -/
noncomputable def phaseIntegral (μ : Measure α) (k : α → P →L[ℝ] ℝ) (c : α → F) (p : P) : F :=
  ∫ ξ, Complex.exp (((k ξ p : ℝ) : ℂ) * Complex.I) • c ξ ∂μ

/-- All moments of the amplitude `c` with respect to the wave covectors `k` are integrable. -/
structure HasIntegrableMoments (μ : Measure α) (k : α → P →L[ℝ] ℝ) (c : α → F) : Prop where
  /-- The wave covectors depend measurably on the label. -/
  wave : AEStronglyMeasurable k μ
  /-- The amplitude is measurable. -/
  amplitude : AEStronglyMeasurable c μ
  /-- The moments are integrable. -/
  moments : ∀ n : ℕ, Integrable (fun ξ => ‖k ξ‖ ^ n * ‖c ξ‖) μ

variable {k : α → P →L[ℝ] ℝ} {c : α → F}

namespace HasIntegrableMoments

theorem aestronglyMeasurable (h : HasIntegrableMoments μ k c) (p : P) :
    AEStronglyMeasurable (fun ξ => Complex.exp (((k ξ p : ℝ) : ℂ) * Complex.I) • c ξ) μ := by
  have h1 : AEStronglyMeasurable (fun ξ => k ξ p) μ :=
    (ContinuousLinearMap.apply ℝ ℝ p).continuous.comp_aestronglyMeasurable h.wave
  have h2 : Continuous fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  exact (h2.comp_aestronglyMeasurable h1).smul h.amplitude

theorem integrable (h : HasIntegrableMoments μ k c) (p : P) :
    Integrable (fun ξ => Complex.exp (((k ξ p : ℝ) : ℂ) * Complex.I) • c ξ) μ :=
  (h.moments 0).mono' (h.aestronglyMeasurable p) (ae_of_all _ fun ξ => by
    rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, pow_zero, one_mul])

omit [NormedSpace ℂ F] in
/-- Multiplying the amplitude by a factor that is linear in the wave covector keeps the moments
integrable. -/
theorem of_le {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G]
    {d : α → G} (h : HasIntegrableMoments μ k c) (hd : AEStronglyMeasurable d μ) {C : ℝ}
    (hb : ∀ ξ, ‖d ξ‖ ≤ C * (‖k ξ‖ * ‖c ξ‖)) : HasIntegrableMoments μ k d := by
  refine ⟨h.wave, hd, fun n => ((h.moments (n + 1)).const_mul C).mono'
    ((h.wave.norm.pow n).mul hd.norm) (ae_of_all _ fun ξ => ?_)⟩
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))]
  refine (mul_le_mul_of_nonneg_left (hb ξ) (pow_nonneg (norm_nonneg _) _)).trans_eq ?_
  ring

/-- The amplitude of the derivative in the direction `v`. -/
theorem lineDeriv (h : HasIntegrableMoments μ k c) (v : P) :
    HasIntegrableMoments μ k fun ξ => (((k ξ v : ℝ) : ℂ) * Complex.I) • c ξ := by
  refine h.of_le ?_ (C := ‖v‖) fun ξ => ?_
  · have h1 : AEStronglyMeasurable (fun ξ => k ξ v) μ :=
      (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_aestronglyMeasurable h.wave
    exact ((Complex.continuous_ofReal.mul continuous_const).comp_aestronglyMeasurable h1).smul
      h.amplitude
  · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, ← mul_assoc,
      mul_comm ‖v‖]
    exact mul_le_mul_of_nonneg_right ((k ξ).le_opNorm v) (norm_nonneg _)

end HasIntegrableMoments

/-- The amplitude of the total derivative. -/
noncomputable def derivAmplitude (k : α → P →L[ℝ] ℝ) (c : α → F) (ξ : α) : P →L[ℝ] F :=
  (k ξ).smulRight (Complex.I • c ξ)

theorem HasIntegrableMoments.derivAmplitude (h : HasIntegrableMoments μ k c) :
    HasIntegrableMoments μ k (derivAmplitude k c) := by
  refine h.of_le ?_ (C := 1) fun ξ => ?_
  · have hc : Continuous fun q : (P →L[ℝ] ℝ) × F => q.1.smulRight q.2 :=
      isBoundedBilinearMap_smulRight.continuous
    exact (hc.comp_aestronglyMeasurable
      (h.wave.prodMk (h.amplitude.const_smul Complex.I)) :)
  · rw [PhysicsMath.Mathematics.derivAmplitude, ContinuousLinearMap.norm_smulRight_apply,
      norm_smul, Complex.norm_I, one_mul, one_mul]

theorem hasFDerivAt_phaseIntegral (h : HasIntegrableMoments μ k c) (p : P) :
    HasFDerivAt (phaseIntegral μ k c) (phaseIntegral μ k (derivAmplitude k c) p) p := by
  have hd := h.derivAmplitude
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q ξ => Complex.exp (((k ξ q : ℝ) : ℂ) * Complex.I) • derivAmplitude k c ξ)
    (bound := fun ξ => ‖k ξ‖ ^ 1 * ‖c ξ‖) univ_mem
    (Eventually.of_forall h.aestronglyMeasurable) (h.integrable p) (hd.aestronglyMeasurable p)
    (ae_of_all _ fun ξ q _ => ?_) (h.moments 1) (ae_of_all _ fun ξ q _ => ?_)
  · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, one_mul, derivAmplitude,
      ContinuousLinearMap.norm_smulRight_apply, norm_smul, Complex.norm_I, one_mul, pow_one]
  · have h1 : HasFDerivAt (fun q => (((k ξ q : ℝ)) : ℂ) * Complex.I)
        ((Complex.I : ℂ) • (Complex.ofRealCLM ∘L k ξ)) q := by
      exact (Complex.ofRealCLM.hasFDerivAt.comp q (k ξ).hasFDerivAt).mul_const Complex.I
    refine (h1.cexp.smul_const (c ξ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [derivAmplitude, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul]
    rw [← Complex.coe_smul (k ξ v) (Complex.I • c ξ), smul_smul, smul_smul]
    congr 1
    ring

/-- The derivative along the line `s ↦ p + s v` is the superposition with the amplitude
`i k(ξ) v c(ξ)`. -/
theorem hasDerivAt_phaseIntegral_line (h : HasIntegrableMoments μ k c) (p v : P) (s : ℝ) :
    HasDerivAt (fun s => phaseIntegral μ k c (p + s • v))
      (phaseIntegral μ k (fun ξ => (((k ξ v : ℝ) : ℂ) * Complex.I) • c ξ) (p + s • v)) s := by
  have h1 : HasDerivAt (fun s : ℝ => p + s • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add p
  refine ((hasFDerivAt_phaseIntegral h (p + s • v)).comp_hasDerivAt s h1).congr_deriv ?_
  rw [phaseIntegral, phaseIntegral,
    ContinuousLinearMap.integral_apply (h.derivAmplitude.integrable _)]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  change Complex.exp _ • ((k ξ v) • (Complex.I • c ξ)) = _
  rw [← Complex.coe_smul (k ξ v) (Complex.I • c ξ), smul_smul (((k ξ v : ℝ)) : ℂ)]

/-- A superposition of plane waves with integrable moments is smooth. -/
theorem contDiff_phaseIntegral (h : HasIntegrableMoments μ k c) (n : ℕ) :
    ContDiff ℝ n (phaseIntegral μ k c) := by
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun p =>
      (hasFDerivAt_phaseIntegral h p).continuousAt)
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_phaseIntegral h p).differentiableAt,
      by simp, ?_⟩
    rw [funext fun p => (hasFDerivAt_phaseIntegral h p).fderiv]
    exact ih h.derivAmplitude

end PhysicsMath.Mathematics
