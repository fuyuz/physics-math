module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.IntegrationByParts
public import PhysicsMath.Mathematics.MaximumPrinciple

/-!
# The integral of a divergence over all of space

If a `C¹` field on `ℝᵈ` falls off like `1/‖x‖ᵈ` and its divergence is integrable, then the integral
of the divergence is zero. The field itself need not be integrable.

## Main result
- `integral_divergence_eq_zero`
-/

@[expose] public section

open MeasureTheory Filter Metric
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- **No flux through the sphere at infinity**: for a `C¹` field with `|F_i x| ≤ C/‖x‖ᵈ` far away
and an integrable divergence, `∫ ∇·F = 0`. -/
theorem integral_divergence_eq_zero {F : (Fin d → ℝ) → Fin d → ℝ}
    (hF : ∀ i, ContDiff ℝ 1 fun x => F x i) {C R : ℝ}
    (hb : ∀ x, R ≤ ‖x‖ → ∀ i, |F x i| ≤ C / ‖x‖ ^ d)
    (hint : Integrable fun x => ∑ i, partialDeriv i (fun y => F y i) x) :
    ∫ x, ∑ i, partialDeriv i (fun y => F y i) x = 0 := by
  -- cutoff functions `χ_n(x) = χ(x/(n+1))`
  let χ : ContDiffBump (0 : Fin d → ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 1 χ := χ.contDiff
  obtain ⟨M, hM⟩ := (hχ.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set l : ℕ → ℝ := fun n => (n : ℝ) + 1 with hl
  have hl0 : ∀ n, 0 < l n := fun n => by positivity
  set g : ℕ → (Fin d → ℝ) → ℝ := fun n x => χ ((l n)⁻¹ • x) with hg
  have hgd : ∀ n, ContDiff ℝ 1 (g n) := fun n => hχ.comp (contDiff_const_smul _)
  have hgs : ∀ n, HasCompactSupport (g n) := fun n =>
    χ.hasCompactSupport.comp_smul (inv_ne_zero (hl0 n).ne')
  have hg1 : ∀ n x, ‖x‖ ≤ l n → g n x = 1 := by
    intro n x hx
    refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (hl0 n).le, inv_mul_le_iff₀ (hl0 n)]
    exact hx.trans_eq (mul_one _).symm
  have hdg : ∀ n i x, partialDeriv i (g n) x
      = (l n)⁻¹ * fderiv ℝ χ ((l n)⁻¹ • x) (Pi.single i 1) := by
    intro n i x
    have h := (hχ.differentiable one_ne_zero ((l n)⁻¹ • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (l n)⁻¹)
    have h' : fderiv ℝ (g n) x = _ := h.fderiv
    simp [partialDeriv, h']
  -- the cutoff derivative lives in the shell `l ≤ ‖x‖ ≤ 2 l`
  have hdg0 : ∀ n i x, ‖x‖ < l n ∨ 2 * l n < ‖x‖ → partialDeriv i (g n) x = 0 := by
    intro n i x hx
    rcases hx with h | h
    · have h0 : g n =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h] with y hy
        exact hg1 n y (le_of_lt hy)
      rw [partialDeriv_congr_of_eventuallyEq h0, partialDeriv_const]
    · have h0 : g n =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
        refine χ.zero_of_le_dist ?_
        rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg (hl0 n).le,
          le_inv_mul_iff₀ (hl0 n), mul_comm]
        exact le_of_lt hy
      rw [partialDeriv_congr_of_eventuallyEq h0, partialDeriv_const]
  have hl_top : Tendsto l atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  -- the cut off integrals tend to the integral
  have h1 : Tendsto (fun n => ∫ x, g n x * ∑ i, partialDeriv i (fun y => F y i) x) atTop
      (𝓝 (∫ x, ∑ i, partialDeriv i (fun y => F y i) x)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖∑ i, partialDeriv i (fun y => F y i) x‖)
      (fun n => (hgd n).continuous.aestronglyMeasurable.mul hint.aestronglyMeasurable)
      hint.norm (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) χ.le_one
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [hl_top.eventually_ge_atTop ‖x‖] with n hn
      rw [hg1 n x hn, one_mul]
  -- and, by parts, to zero
  have h2 : Tendsto (fun n => ∫ x, g n x * ∑ i, partialDeriv i (fun y => F y i) x) atTop
      (𝓝 0) := by
    have hparts : ∀ n, ∫ x, g n x * ∑ i, partialDeriv i (fun y => F y i) x
        = -∫ x, ∑ i, F x i * partialDeriv i (g n) x := by
      intro n
      have hi1 : ∀ i, Integrable fun x => g n x * partialDeriv i (fun y => F y i) x := fun i =>
        ((hgd n).continuous.mul (continuous_partialDeriv (hF i))).integrable_of_hasCompactSupport
          (hgs n).mul_right
      have hi2 : ∀ i, Integrable fun x => F x i * partialDeriv i (g n) x := fun i =>
        ((hF i).continuous.mul
          (continuous_partialDeriv (hgd n))).integrable_of_hasCompactSupport
          (hasCompactSupport_partialDeriv (hgs n)).mul_left
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => hi1 i, integral_finsetSum _ fun i _ => hi2 i,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_mul_partialDeriv (hF i) (hgd n) (hgs n), neg_neg]
      simp only [mul_comm (g n _)]
    simp only [hparts]
    rw [← neg_zero]
    refine Tendsto.neg ?_
    refine squeeze_zero_norm' (a := fun n => d * |C| * M * 4 ^ d / l n) ?_
      (tendsto_const_nhds.div_atTop hl_top)
    filter_upwards [hl_top.eventually_ge_atTop R] with n hn
    have hln := hl0 n
    set K : ℝ := d * (|C| / l n ^ d * ((l n)⁻¹ * M)) with hK
    have hbound : ∀ x, ‖∑ i, F x i * partialDeriv i (g n) x‖
        ≤ (closedBall (0 : Fin d → ℝ) (2 * l n)).indicator (fun _ => K) x := by
      intro x
      by_cases hx : ‖x‖ < l n ∨ 2 * l n < ‖x‖
      · simp only [hdg0 n _ x hx, mul_zero, Finset.sum_const_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => by positivity) _
      · rw [not_or, not_lt, not_lt] at hx
        rw [Set.indicator_of_mem (mem_closedBall_zero_iff.2 hx.2), hK]
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (|C| / l n ^ d * ((l n)⁻¹ * M)) fun i _ => ?_).trans_eq
          (by rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        have hF' : |F x i| ≤ |C| / l n ^ d := by
          refine (hb x (hn.trans hx.1) i).trans ?_
          exact div_le_div₀ (abs_nonneg _) (le_abs_self C) (pow_pos hln _)
            (pow_le_pow_left₀ hln.le hx.1 _)
        have hg' : |partialDeriv i (g n) x| ≤ (l n)⁻¹ * M := by
          rw [hdg, abs_mul, abs_of_pos (inv_pos.2 hln)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hln.le)
          refine ((fderiv ℝ χ _).le_opNorm _).trans ?_
          rw [Pi.norm_single, norm_one, mul_one]
          exact hM _
        exact mul_le_mul hF' hg' (abs_nonneg _) (by positivity)
    refine (norm_integral_le_of_norm_le ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (ae_of_all _ hbound)).trans_eq ?_
    have h2l : (0 : ℝ) ≤ 2 * l n := by positivity
    rw [integral_indicator_const _ measurableSet_closedBall, measureReal_def,
      Real.volume_pi_closedBall _ h2l, ENNReal.toReal_ofReal (by positivity), Fintype.card_fin,
      smul_eq_mul, hK, show 2 * (2 * l n) = 4 * l n by ring, mul_pow]
    have := pow_ne_zero d hln.ne'
    field_simp
  exact tendsto_nhds_unique h1 h2

end PhysicsMath.Mathematics
