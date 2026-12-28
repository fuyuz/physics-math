module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Basic.Real.Sign
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.GlobalFlow
public import PhysicsMath.Mathematics.PoissonKernelIntegral
public import PhysicsMath.Mathematics.ScalarAutonomousODE

/-!
# Two coupled oscillators: Adler's equation

The difference `φ` of the phases of two oscillators with a detuning `Δω` and a coupling `K`
obeys `φ' = Δω - K sin φ` (Adler). This is the description of the system, not derived here from
the equations of particular oscillators.

## Physical assumptions
None.

## Main definitions
- `adlerField`, `IsAdlerSolution`

## Main results
- `exists_isAdlerSolution`
- `exists_adlerField_eq_zero_iff`: a phase-locked state exists exactly if `|Δω| ≤ |K|`
- `IsAdlerSolution.tendsto_locked`: then every solution converges to a locked state
- `IsAdlerSolution.abs_sub_drift_le`, `IsAdlerSolution.tendsto_div`: otherwise the phase drifts
  with the mean frequency `sign Δω √(Δω² - K²)`

## References
- R. Adler, *A study of locking phenomena in oscillators*, Proc. IRE **34**, 351 (1946)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology NNReal

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open Mathematics

variable {Δω K : ℝ} {φ : ℝ → ℝ}

/-- The right-hand side `Δω - K sin φ`. -/
noncomputable def adlerField (Δω K φ : ℝ) : ℝ := Δω - K * sin φ

/-- `φ` solves **Adler's equation** at all times. -/
def IsAdlerSolution (Δω K : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t, HasDerivAt φ (adlerField Δω K (φ t)) t

theorem lipschitzWith_adlerField (Δω K : ℝ) : LipschitzWith ‖K‖₊ (adlerField Δω K) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq, adlerField, adlerField,
    sub_sub_sub_cancel_left, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_sub_comm x]
  have h := lipschitzWith_sin.dist_le_mul y x
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h

/-- There is a solution from every initial phase. -/
theorem exists_isAdlerSolution (Δω K φ₀ : ℝ) : ∃ φ, φ 0 = φ₀ ∧ IsAdlerSolution Δω K φ := by
  obtain ⟨Z, _, h0, h⟩ := exists_isTame_flow (P := ℝ) (b := fun _ => adlerField Δω K)
    ((lipschitzWith_adlerField Δω K).continuous.comp continuous_snd)
    fun _ => lipschitzWith_adlerField Δω K
  exact ⟨fun t => Z t φ₀, h0 φ₀, h φ₀⟩

/-- **A phase-locked state exists exactly if the detuning does not exceed the coupling.** -/
theorem exists_adlerField_eq_zero_iff : (∃ φ, adlerField Δω K φ = 0) ↔ |Δω| ≤ |K| := by
  constructor
  · rintro ⟨φ, h⟩
    rw [adlerField, sub_eq_zero] at h
    rw [h, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg K) (abs_sin_le_one φ)
  · intro h
    rcases eq_or_ne K 0 with hK | hK
    · rw [hK, abs_zero] at h
      exact ⟨0, by rw [adlerField, sin_zero, mul_zero, sub_zero, abs_nonpos_iff.mp h]⟩
    have h1 : |Δω / K| ≤ 1 := by rwa [abs_div, div_le_one (abs_pos.mpr hK)]
    refine ⟨arcsin (Δω / K), ?_⟩
    rw [adlerField, sin_arcsin (abs_le.mp h1).1 (abs_le.mp h1).2, mul_div_cancel₀ _ hK, sub_self]

/-- **Locking**: if `|Δω| ≤ |K|`, every solution converges to a phase-locked state. -/
theorem IsAdlerSolution.tendsto_locked (h : IsAdlerSolution Δω K φ) (hK : |Δω| ≤ |K|) :
    ∃ L, adlerField Δω K L = 0 ∧ Tendsto φ atTop (𝓝 L) := by
  obtain ⟨c, hc⟩ := exists_adlerField_eq_zero_iff.mpr hK
  have hper : ∀ n : ℤ, adlerField Δω K (c + n * (2 * π)) = 0 := fun n => by
    rw [adlerField, sin_add_int_mul_two_pi, ← adlerField, hc]
  have h2π : 0 < 2 * π := by positivity
  obtain ⟨n, hn⟩ := exists_int_gt ((φ 0 - c) / (2 * π))
  obtain ⟨m, hm⟩ := exists_int_lt ((φ 0 - c) / (2 * π))
  rw [div_lt_iff₀ h2π] at hn
  rw [lt_div_iff₀ h2π] at hm
  have hb := lt_of_zero_above (lipschitzWith_adlerField Δω K) h (hper n) (by linarith)
  have ha := gt_of_zero_below (lipschitzWith_adlerField Δω K) h (hper m) (by linarith)
  exact exists_tendsto_of_bounded (lipschitzWith_adlerField Δω K) h (fun t => (ha t).le)
    fun t => (hb t).le

/-- The mean frequency of the drifting phase. -/
noncomputable def driftFrequency (Δω K : ℝ) : ℝ := Real.sign Δω * √(Δω ^ 2 - K ^ 2)

private theorem integral_inv_adlerField (h : |K| < |Δω|) :
    ∫ x in (0 : ℝ)..2 * π, (adlerField Δω K x)⁻¹ = 2 * π / driftFrequency Δω K := by
  have hΔ : Δω ≠ 0 := abs_pos.mp ((abs_nonneg K).trans_lt h)
  simp only [adlerField, ← one_div, driftFrequency]
  rcases lt_or_gt_of_ne hΔ with hneg | hpos
  · rw [abs_of_neg hneg, ← abs_neg] at h
    have h1 : ∀ x, 1 / (Δω - K * sin x) = -(1 / (-Δω - -K * sin x)) := fun x => by
      rw [← one_div_neg_eq_neg_one_div]
      ring
    simp only [h1, intervalIntegral.integral_neg]
    rw [integral_one_div_sub_mul_sin h, Real.sign_of_neg hneg, neg_sq, neg_sq, neg_one_mul,
      div_neg]
  · rw [abs_of_pos hpos] at h
    rw [integral_one_div_sub_mul_sin h, Real.sign_of_pos hpos, one_mul]

/-- **Drift**: if `|K| < |Δω|`, the phase stays within a bounded distance of a uniform rotation
with the frequency `driftFrequency Δω K`. -/
theorem IsAdlerSolution.abs_sub_drift_le (h : IsAdlerSolution Δω K φ) (hK : |K| < |Δω|) :
    ∃ C, ∀ t, |φ t - φ 0 - driftFrequency Δω K * t| ≤ C := by
  set f := adlerField Δω K with hf
  set v := driftFrequency Δω K with hv
  have hf0 : ∀ x, f x ≠ 0 := fun x hx => by
    have := exists_adlerField_eq_zero_iff.mp ⟨x, hx⟩
    exact absurd hK (not_lt.mpr this)
  have hv0 : v ≠ 0 := by
    have hΔ : Δω ≠ 0 := abs_pos.mp ((abs_nonneg K).trans_lt hK)
    refine mul_ne_zero (mt Real.sign_eq_zero_iff.mp hΔ) (Real.sqrt_pos.mpr ?_).ne'
    exact sub_pos.mpr (sq_lt_sq.mpr hK)
  have hinv : Continuous fun x => (f x)⁻¹ :=
    (lipschitzWith_adlerField Δω K).continuous.inv₀ hf0
  -- the time needed to reach a phase
  set τ : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..x, (f y)⁻¹ with hτ
  have hτd : ∀ x, HasDerivAt τ (f x)⁻¹ x := fun x =>
    (hinv.integral_hasStrictDerivAt 0 x).hasDerivAt
  have htime : ∀ t, τ (φ t) = τ (φ 0) + t := fun t => by
    have hd : ∀ s, HasDerivAt (fun s => τ (φ s) - s) 0 s := fun s => by
      refine (((hτd (φ s)).comp s (h s)).sub (hasDerivAt_id s)).congr_deriv ?_
      rw [← hf, inv_mul_cancel₀ (hf0 _), sub_self]
    have := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    linarith
  have hper : Function.Periodic (fun x => (f x)⁻¹) (2 * π) := fun x => by
    simp only [hf, adlerField, sin_add_two_pi]
  set g : ℝ → ℝ := fun x => τ x - x / v with hg
  have hgper : Function.Periodic g (2 * π) := fun x => by
    have h1 : τ (x + 2 * π) = τ x + 2 * π / v := by
      have h2 := hper.intervalIntegral_add_eq x 0
      have h3 := integral_inv_adlerField hK
      rw [← hf, ← hv] at h3
      rw [zero_add, h3] at h2
      rw [hτ, ← h2, intervalIntegral.integral_add_adjacent_intervals
        (hinv.intervalIntegrable _ _) (hinv.intervalIntegrable _ _)]
    simp only [hg, h1]
    ring
  have hgc : Continuous g := by
    have : Continuous τ := continuous_iff_continuousAt.mpr fun x => (hτd x).continuousAt
    exact this.sub (continuous_id.div_const v)
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp
    (hgper.isBounded_of_continuous two_pi_pos.ne' hgc)
  refine ⟨|v| * (C + C), fun t => ?_⟩
  have h1 : φ t - φ 0 - v * t = v * (g (φ 0) - g (φ t)) := by
    have h2 := htime t
    simp only [hg]
    field_simp
    linear_combination v * h2
  rw [h1, abs_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ?_ ?_)) (abs_nonneg _)
  exacts [hC _ (mem_range_self _), hC _ (mem_range_self _)]

/-- **The mean frequency of a drifting phase** is `sign Δω √(Δω² - K²)`. -/
theorem IsAdlerSolution.tendsto_div (h : IsAdlerSolution Δω K φ) (hK : |K| < |Δω|) :
    Tendsto (fun t => φ t / t) atTop (𝓝 (driftFrequency Δω K)) := by
  obtain ⟨C, hC⟩ := h.abs_sub_drift_le hK
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun t : ℝ => (C + |φ 0|) / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h0
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Real.norm_eq_abs, div_sub' ht.ne', abs_div, abs_of_pos ht, mul_comm t]
  refine div_le_div_of_nonneg_right ?_ ht.le
  have h1 := abs_add_le (φ t - φ 0 - driftFrequency Δω K * t) (φ 0)
  rw [show φ t - φ 0 - driftFrequency Δω K * t + φ 0 = φ t - driftFrequency Δω K * t by ring]
    at h1
  linarith [hC t]

end PhysicsMath.StatisticalMechanics.SelfOrganization
