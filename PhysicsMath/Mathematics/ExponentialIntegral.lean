module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivatives of superpositions of exponentials

`F(v) = ∫ e^{L_ξ v} g(ξ) dξ` with linear forms `L_ξ` whose real part is not positive on an open
set can be differentiated under the integral as often as `‖L_ξ‖ⁿ ‖g ξ‖` is integrable. Pure
analysis; no physical assumption is used.

## Main results
- `hasFDerivAt_integral_cexp`
- `contDiffOn_integral_cexp`
- `fderiv_integral_cexp_apply`
-/

@[expose] public section

open MeasureTheory Complex
open scoped Topology

namespace PhysicsMath.Mathematics

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {L : α → E →L[ℝ] ℂ} {s : Set E}

private theorem norm_cexp_le_one {z : ℂ} (h : z.re ≤ 0) : ‖exp z‖ ≤ 1 := by
  rw [norm_exp]
  exact Real.exp_le_one_iff.2 h

private theorem aestronglyMeasurable_cexp_smul {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℂ G] {g : α → G} (hL : AEStronglyMeasurable L μ) (hg : AEStronglyMeasurable g μ)
    (v : E) : AEStronglyMeasurable (fun ξ => exp (L ξ v) • g ξ) μ :=
  (continuous_exp.comp_aestronglyMeasurable (hL.apply_continuousLinearMap v)).smul hg

theorem integrable_cexp_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] {g : α → G}
    (hL : AEStronglyMeasurable L μ) (hre : ∀ v ∈ s, ∀ ξ, (L ξ v).re ≤ 0) (hg : Integrable g μ)
    {v : E} (hv : v ∈ s) : Integrable (fun ξ => exp (L ξ v) • g ξ) μ := by
  refine hg.norm.mono' (aestronglyMeasurable_cexp_smul hL hg.aestronglyMeasurable v)
    (ae_of_all _ fun ξ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_le_one (hre v hv ξ))

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
  [IsScalarTower ℝ ℂ G]

/-- The derivative `w ↦ L_ξ w • g ξ` of the exponent. -/
noncomputable def expDerivDensity (L : α → E →L[ℝ] ℂ) (g : α → G) (ξ : α) : E →L[ℝ] G :=
  (L ξ).smulRight (g ξ)

private theorem aestronglyMeasurable_expDerivDensity {g : α → G} (hL : AEStronglyMeasurable L μ)
    (hg : AEStronglyMeasurable g μ) : AEStronglyMeasurable (expDerivDensity L g) μ := by
  have e : expDerivDensity L g = fun ξ => ContinuousLinearMap.compL ℝ E ℂ G
      ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] G →L[ℝ] G).flip (g ξ)) (L ξ) := rfl
  rw [e]
  exact (ContinuousLinearMap.compL ℝ E ℂ G).aestronglyMeasurable_comp₂
    ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] G →L[ℝ] G).flip.continuous.comp_aestronglyMeasurable
      hg) hL

omit [MeasurableSpace α] in
private theorem norm_expDerivDensity_le (g : α → G) (ξ : α) :
    ‖expDerivDensity L g ξ‖ ≤ ‖L ξ‖ * ‖g ξ‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [expDerivDensity, ContinuousLinearMap.smulRight_apply, norm_smul, mul_right_comm]
  exact mul_le_mul_of_nonneg_right ((L ξ).le_opNorm v) (norm_nonneg _)

/-- **Differentiation under the integral** of a superposition of exponentials. -/
theorem hasFDerivAt_integral_cexp {g : α → G} (hs : IsOpen s) (hL : AEStronglyMeasurable L μ)
    (hre : ∀ v ∈ s, ∀ ξ, (L ξ v).re ≤ 0) (hg : Integrable g μ)
    (hg1 : Integrable (fun ξ => ‖L ξ‖ * ‖g ξ‖) μ) {v : E} (hv : v ∈ s) :
    HasFDerivAt (fun w => ∫ ξ, exp (L ξ w) • g ξ ∂μ)
      (∫ ξ, exp (L ξ v) • expDerivDensity L g ξ ∂μ) v := by
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun w ξ => exp (L ξ w) • g ξ) (F' := fun w ξ => exp (L ξ w) • expDerivDensity L g ξ)
    (hs.mem_nhds hv) (Filter.Eventually.of_forall fun w =>
      aestronglyMeasurable_cexp_smul hL hg.aestronglyMeasurable w)
    (integrable_cexp_smul hL hre hg hv) (aestronglyMeasurable_cexp_smul hL
      (aestronglyMeasurable_expDerivDensity hL hg.aestronglyMeasurable) v)
    (ae_of_all _ fun ξ w hw => ?_) hg1 (ae_of_all _ fun ξ w _ => ?_)
  · rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_le_one (hre w hw ξ))).trans
      (norm_expDerivDensity_le g ξ)
  · have h : HasFDerivAt (fun w => exp (L ξ w)) (exp (L ξ w) • L ξ) w := (L ξ).hasFDerivAt.cexp
    refine (h.smul_const (g ξ)).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun u => ?_
    simp [expDerivDensity, mul_smul]

/-- A superposition of exponentials is `n` times continuously differentiable if
`‖L_ξ‖ᵐ ‖g ξ‖` is integrable for `m ≤ n`. -/
theorem contDiffOn_integral_cexp.{u} {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : α → E →L[ℝ] ℂ} {s : Set E} (hs : IsOpen s) (hL : AEStronglyMeasurable L μ)
    (hre : ∀ v ∈ s, ∀ ξ, (L ξ v).re ≤ 0) (n : ℕ) :
    ∀ {G : Type u} [NormedAddCommGroup G] [NormedSpace ℂ G] [NormedSpace ℝ G]
      [IsScalarTower ℝ ℂ G] {g : α → G}, AEStronglyMeasurable g μ →
      (∀ m ≤ n, Integrable (fun ξ => ‖L ξ‖ ^ m * ‖g ξ‖) μ) →
      ContDiffOn ℝ n (fun w => ∫ ξ, exp (L ξ w) • g ξ ∂μ) s := by
  induction n with
  | zero =>
    intro G _ _ _ _ g hg hint
    have hg' : Integrable g μ := (integrable_norm_iff hg).1 (by simpa using hint 0 le_rfl)
    rw [Nat.cast_zero, contDiffOn_zero]
    refine continuousOn_of_dominated (bound := fun ξ => ‖g ξ‖)
      (fun w _ => aestronglyMeasurable_cexp_smul hL hg w)
      (fun w hw => ae_of_all _ fun ξ => ?_) hg'.norm (ae_of_all _ fun ξ => ?_)
    · rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) (norm_cexp_le_one (hre w hw ξ))
    · exact ((continuous_exp.comp (L ξ).continuous).smul continuous_const).continuousOn
  | succ n ih =>
    intro G _ _ _ _ g hg hint
    have hg' : Integrable g μ :=
      (integrable_norm_iff hg).1 (by simpa using hint 0 (Nat.zero_le _))
    have hg1 : Integrable (fun ξ => ‖L ξ‖ * ‖g ξ‖) μ := by
      simpa using hint 1 (Nat.succ_le_succ (Nat.zero_le _))
    have hd := fun w (hw : w ∈ s) => hasFDerivAt_integral_cexp hs hL hre hg' hg1 hw
    rw [Nat.cast_succ, contDiffOn_succ_iff_fderiv_of_isOpen hs]
    refine ⟨fun w hw => (hd w hw).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    have hgm := aestronglyMeasurable_expDerivDensity hL hg
    refine (ih (G := E →L[ℝ] G) (g := expDerivDensity L g) hgm fun m hm => ?_).congr
      fun w hw => (hd w hw).fderiv
    refine (hint (m + 1) (Nat.succ_le_succ hm)).mono'
      ((hL.norm.pow m).mul hgm.norm) (ae_of_all _ fun ξ => ?_)
    rw [Real.norm_of_nonneg (by positivity), pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_expDerivDensity_le g ξ) (by positivity)

/-- The derivative in the direction `u` brings down the factor `L_ξ u`. -/
theorem fderiv_integral_cexp_apply [CompleteSpace G] {g : α → G} (hs : IsOpen s)
    (hL : AEStronglyMeasurable L μ) (hre : ∀ v ∈ s, ∀ ξ, (L ξ v).re ≤ 0) (hg : Integrable g μ)
    (hg1 : Integrable (fun ξ => ‖L ξ‖ * ‖g ξ‖) μ) {v : E} (hv : v ∈ s) (u : E) :
    fderiv ℝ (fun w => ∫ ξ, exp (L ξ w) • g ξ ∂μ) v u
      = ∫ ξ, exp (L ξ v) • (L ξ u • g ξ) ∂μ := by
  have hgm := aestronglyMeasurable_expDerivDensity hL hg.aestronglyMeasurable
  have hd : Integrable (expDerivDensity L g) μ :=
    hg1.mono' hgm (ae_of_all _ (norm_expDerivDensity_le g))
  rw [(hasFDerivAt_integral_cexp hs hL hre hg hg1 hv).fderiv,
    ContinuousLinearMap.integral_apply (integrable_cexp_smul hL hre hd hv)]
  rfl

end PhysicsMath.Mathematics
