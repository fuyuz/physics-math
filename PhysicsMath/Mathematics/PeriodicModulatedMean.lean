module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Time averages of a periodic function times a rotating phase

`g` has the period `P` and `F t = e^{iat} g t`. The mean `(1/T) ∫₀ᵀ F` tends to `0` if
`e^{iaP} ≠ 1`, and to the average over one period if `e^{iaP} = 1`. Pure analysis; no physical
assumption is used.
-/

@[expose] public section

open Real Filter Complex intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

/-- If `G T - m T` stays bounded then `G T/T → m`. -/
theorem tendsto_div_of_norm_sub_le {G : ℝ → ℂ} {m : ℂ} {C : ℝ} (h : ∀ T, ‖G T - T * m‖ ≤ C) :
    Tendsto (fun T : ℝ => G T / T) atTop (𝓝 m) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_id)
  filter_upwards [eventually_gt_atTop 0] with T hT
  have hT' : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 hT.ne'
  rw [div_sub' hT', norm_div, norm_real, Real.norm_of_nonneg hT.le, id]
  exact div_le_div_of_nonneg_right (h T) hT.le

/-- A function whose modulus has the period `P` and that is continuous is bounded. -/
private theorem exists_norm_le_of_periodic {H : ℝ → ℂ} {P : ℝ} (hP : P ≠ 0) (hc : Continuous H)
    (h : Function.Periodic (fun t => ‖H t‖) P) : ∃ C, ∀ t, ‖H t‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (h.isBounded_of_continuous hP hc.norm)
  exact ⟨C, fun t => (le_abs_self _).trans (hC _ (Set.mem_range_self t))⟩

private theorem integral_add_period {F : ℝ → ℂ} (hF : Continuous F) {P : ℝ} {z : ℂ}
    (h : ∀ t, F (t + P) = z * F t) (T : ℝ) :
    ∫ t in (0 : ℝ)..(T + P), F t = (∫ t in (0 : ℝ)..P, F t) + z * ∫ t in (0 : ℝ)..T, F t := by
  rw [← integral_add_adjacent_intervals (b := P) (hF.intervalIntegrable _ _)
    (hF.intervalIntegrable _ _), ← intervalIntegral.integral_const_mul]
  congr 1
  simp only [← h]
  rw [integral_comp_add_right F, zero_add]

/-- **The mean of `F` with `F (t + P) = z F t`, `‖z‖ = 1`, `z ≠ 1`, vanishes.** -/
theorem tendsto_mean_zero_of_quasiperiodic {F : ℝ → ℂ} (hF : Continuous F) {P : ℝ} (hP : P ≠ 0)
    {z : ℂ} (hz : ‖z‖ = 1) (hz1 : z ≠ 1) (h : ∀ t, F (t + P) = z * F t) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, F t) / T) atTop (𝓝 0) := by
  have h1 : 1 - z ≠ 0 := sub_ne_zero.2 hz1.symm
  set K := (∫ t in (0 : ℝ)..P, F t) / (1 - z) with hK
  set H : ℝ → ℂ := fun T => (∫ t in (0 : ℝ)..T, F t) - K with hH
  have hHc : Continuous H := (continuous_primitive (fun a b => hF.intervalIntegrable a b) 0).sub
    continuous_const
  have hper : Function.Periodic (fun t => ‖H t‖) P := fun T => by
    have e : H (T + P) = z * H T := by
      have hK' : K * (1 - z) = ∫ t in (0 : ℝ)..P, F t := by rw [hK, div_mul_cancel₀ _ h1]
      simp only [hH]
      rw [integral_add_period hF h]
      linear_combination -hK'
    simp only [e, norm_mul, hz, one_mul]
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hP hHc hper
  refine tendsto_div_of_norm_sub_le (C := C + ‖K‖) fun T => ?_
  rw [mul_zero, sub_zero]
  calc ‖∫ t in (0 : ℝ)..T, F t‖ = ‖H T + K‖ := by simp only [hH, sub_add_cancel]
    _ ≤ C + ‖K‖ := (norm_add_le _ _).trans (add_le_add (hC T) le_rfl)

/-- **The mean of a periodic function** is its average over one period. -/
theorem tendsto_mean_of_periodic {F : ℝ → ℂ} (hF : Continuous F) {P : ℝ} (hP : P ≠ 0)
    (h : Function.Periodic F P) :
    Tendsto (fun T : ℝ => (∫ t in (0 : ℝ)..T, F t) / T) atTop
      (𝓝 ((∫ t in (0 : ℝ)..P, F t) / P)) := by
  set m := (∫ t in (0 : ℝ)..P, F t) / P with hm
  set H : ℝ → ℂ := fun T => (∫ t in (0 : ℝ)..T, F t) - T * m with hH
  have hHc : Continuous H := (continuous_primitive (fun a b => hF.intervalIntegrable a b) 0).sub
    (continuous_ofReal.mul continuous_const)
  have hper : Function.Periodic (fun t => ‖H t‖) P := fun T => by
    have e : H (T + P) = H T := by
      have hm' : (P : ℂ) * m = ∫ t in (0 : ℝ)..P, F t := by
        rw [hm, mul_div_cancel₀ _ (ofReal_ne_zero.2 hP)]
      simp only [hH]
      rw [integral_add_period (z := 1) hF (fun t => by rw [h t, one_mul]), one_mul, ofReal_add]
      linear_combination -hm'
    simp only [e]
  obtain ⟨C, hC⟩ := exists_norm_le_of_periodic hP hHc hper
  exact tendsto_div_of_norm_sub_le hC

end PhysicsMath.Mathematics
