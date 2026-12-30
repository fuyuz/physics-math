module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# Cut-off functions that exhaust the space

`C¹` functions with compact support on `ℝᵈ`, bounded by `1`, which are eventually `1` at every point
and whose derivatives are bounded by `C/|x|` uniformly. They are used to integrate by parts over the
whole space. Pure analysis; no physical assumption is used.

## Main results
- `exists_exhaustingCutoff`, `tendsto_integral_mul_of_eventually_eq_one`
-/

@[expose] public section

open Set Filter
open scoped Topology ContDiff

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- A sequence of cut-offs `g_n(x) = χ(x/(n+1))`: `g_n = 1` near every `x` with `|x| < n+1`, and
`|∂ᵢ g_n| ≤ C/|x|`. -/
theorem exists_exhaustingCutoff : ∃ (g : ℕ → (Fin d → ℝ) → ℝ) (C : ℝ), 0 ≤ C ∧
    (∀ n, ContDiff ℝ 1 (g n)) ∧ (∀ n, HasCompactSupport (g n)) ∧ (∀ n x, ‖g n x‖ ≤ 1) ∧
    (∀ x, ∀ᶠ n in atTop, g n x = 1) ∧
    (∀ n i x, ‖x‖ ≠ 0 → |partialDeriv i (g n) x| ≤ C / ‖x‖) ∧
    ∀ (n : ℕ) i x, ‖x‖ < n + 1 → partialDeriv i (g n) x = 0 := by
  let χ : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set l : ℕ → ℝ := fun n => (n : ℝ) + 1 with hl
  have hl0 : ∀ n, 0 < l n := fun n => by positivity
  set g : ℕ → (Fin d → ℝ) → ℝ := fun n x => χ ((l n)⁻¹ • x) with hg
  have hgd : ∀ n, ContDiff ℝ 1 (g n) := fun n => hχ.comp (contDiff_const_smul _)
  have hg1 : ∀ n x, ‖x‖ ≤ l n → g n x = 1 := by
    intro n x hx
    refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hl0 n).le, inv_mul_le_iff₀ (hl0 n)]
    exact hx.trans_eq (mul_one _).symm
  have hzero : ∀ (n : ℕ) i x, ‖x‖ < n + 1 → partialDeriv i (g n) x = 0 := by
    intro n i x hx
    have h0 : g n =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖x‖ < l n from hx)] with y hy
      exact hg1 n y (le_of_lt hy)
    rw [partialDeriv_congr_of_eventuallyEq h0, partialDeriv_const]
  refine ⟨g, 2 * M, by positivity, hgd, fun n =>
    χ.hasCompactSupport.comp_smul (inv_ne_zero (hl0 n).ne'), fun n x => ?_, fun x => ?_,
    fun n i x hx => ?_, hzero⟩
  · rw [Real.norm_of_nonneg χ.nonneg]
    exact χ.le_one
  · filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop ‖x‖] with n hn
    exact hg1 n x (hn.trans (le_add_of_nonneg_right zero_le_one))
  have hx0 : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx
  have hdg : partialDeriv i (g n) x = (l n)⁻¹ * fderiv ℝ χ ((l n)⁻¹ • x) (Pi.single i 1) := by
    have h := (hχ.differentiable one_ne_zero ((l n)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (l n)⁻¹)
    have h' : fderiv ℝ (g n) x = _ := h.fderiv
    simp [partialDeriv, h']
  rcases le_or_gt ‖x‖ (2 * l n) with h | h
  · rw [hdg, abs_mul, abs_of_pos (inv_pos.2 (hl0 n))]
    have h1 : |fderiv ℝ χ ((l n)⁻¹ • x) (Pi.single i 1)| ≤ M := by
      refine ((fderiv ℝ χ _).le_opNorm _).trans ?_
      rw [Pi.norm_single, norm_one, mul_one]
      exact hM _
    refine (mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 (hl0 n).le)).trans ?_
    rw [inv_mul_eq_div, div_le_div_iff₀ (hl0 n) hx0]
    nlinarith [mul_le_mul_of_nonneg_left h hM0]
  · have h0 : g n =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
      refine χ.zero_of_le_dist ?_
      rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hl0 n).le,
        le_inv_mul_iff₀ (hl0 n), mul_comm]
      exact le_of_lt hy
    rw [partialDeriv_congr_of_eventuallyEq h0, partialDeriv_const, abs_zero]
    positivity

/-- Cut-offs that are eventually `1` at every point do not change an integral in the limit. -/
theorem tendsto_integral_mul_of_eventually_eq_one {α : Type*} [MeasurableSpace α]
    {μ : MeasureTheory.Measure α} {g : ℕ → α → ℝ}
    (hg : ∀ n, MeasureTheory.AEStronglyMeasurable (g n) μ) (hg1 : ∀ n x, ‖g n x‖ ≤ 1)
    (hlim : ∀ x, ∀ᶠ n in atTop, g n x = 1) {f : α → ℝ} (hf : MeasureTheory.Integrable f μ) :
    Tendsto (fun n => ∫ x, g n x * f x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (hg n).mul hf.aestronglyMeasurable) hf.norm
    (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
  · rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hg1 n x)
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim x] with n hn
    rw [hn, one_mul]

end PhysicsMath.Mathematics
