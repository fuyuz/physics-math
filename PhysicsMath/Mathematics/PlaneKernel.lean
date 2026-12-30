module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The kernels `x₁/|x|²` and `x₂/|x|²` of the plane

The components of the gradient of `log |x|` in `ℝ × ℝ` are locally integrable, since they are
bounded by the inverse of the norm and the plane has two dimensions.

## Main results
- `locallyIntegrable_fst_div_sq`, `locallyIntegrable_snd_div_sq`
- `integrable_fst_div_sq_sub_mul`, `integrable_snd_div_sq_sub_mul`: the integrals of the kernels
  against a continuous integrable density converge
- `integrable_of_integrable_sq_mul`, `integrable_mul_of_abs_le_one_add_sq`: a continuous function
  whose second moment converges is integrable, also with a weight that grows at most like `|x|²`
-/

@[expose] public section

open MeasureTheory

namespace PhysicsMath.Mathematics

/-- A function on the plane that is bounded by the inverse of the norm is locally integrable. -/
private theorem locallyIntegrable_of_abs_le_inv_norm {f : ℝ × ℝ → ℝ} (hm : Measurable f)
    (h : ∀ x, |f x| ≤ ‖x‖⁻¹) : LocallyIntegrable f := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  refine locallyIntegrable_of_norm_le_rpow (C := 1) (α := 1) (by simp) (by simp)
    (ae_of_all _ fun x => ?_) hm.aestronglyMeasurable
  rw [one_mul, Real.rpow_neg_one, Real.norm_eq_abs]
  exact h x

/-- A component divided by the square of the length is at most the inverse of the sup norm. -/
private theorem abs_div_sq_le (x : ℝ × ℝ) {a : ℝ} (ha : |a| ≤ ‖x‖) :
    |a / (x.1 ^ 2 + x.2 ^ 2)| ≤ ‖x‖⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have h2 : ‖x‖ ^ 2 ≤ x.1 ^ 2 + x.2 ^ 2 := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    rcases max_cases |x.1| |x.2| with ⟨e, _⟩ | ⟨e, _⟩
    · rw [e, sq_abs]
      exact le_add_of_nonneg_right (sq_nonneg _)
    · rw [e, sq_abs]
      exact le_add_of_nonneg_left (sq_nonneg _)
  have hS : 0 < x.1 ^ 2 + x.2 ^ 2 := (pow_pos hn 2).trans_le h2
  rw [abs_div, abs_of_pos hS, ← one_div, div_le_div_iff₀ hS hn, one_mul]
  refine le_trans ?_ h2
  rw [pow_two]
  exact mul_le_mul_of_nonneg_right ha hn.le

/-- The kernel `x₁/|x|²` of the plane is locally integrable. -/
theorem locallyIntegrable_fst_div_sq :
    LocallyIntegrable fun x : ℝ × ℝ => x.1 / (x.1 ^ 2 + x.2 ^ 2) :=
  locallyIntegrable_of_abs_le_inv_norm (by fun_prop) fun x => abs_div_sq_le x (norm_fst_le x)

/-- The kernel `x₂/|x|²` of the plane is locally integrable. -/
theorem locallyIntegrable_snd_div_sq :
    LocallyIntegrable fun x : ℝ × ℝ => x.2 / (x.1 ^ 2 + x.2 ^ 2) :=
  locallyIntegrable_of_abs_le_inv_norm (by fun_prop) fun x => abs_div_sq_le x (norm_snd_le x)

/-- The integral of a locally integrable kernel that is at most `1` far away against a continuous
integrable density converges. -/
private theorem integrable_kernel_sub_mul {K ρ : ℝ × ℝ → ℝ} (hK : LocallyIntegrable K)
    (hb : ∀ z, 1 ≤ ‖z‖ → |K z| ≤ 1) (hρ : Continuous ρ) (hi : Integrable ρ) (x : ℝ × ℝ) :
    Integrable fun y => K (x - y) * ρ y := by
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure :=
    inferInstanceAs ((volume.prod volume : Measure (ℝ × ℝ)).IsAddHaarMeasure)
  set B := Metric.closedBall (0 : ℝ × ℝ) 1 with hB
  obtain ⟨C, hC⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hρ.continuousOn
  have hnear : Integrable fun y => B.indicator K (x - y) * ρ y := by
    have hBi : Integrable (B.indicator K) :=
      (hK.integrableOn_isCompact (isCompact_closedBall _ _)).integrable_indicator
        Metric.isClosed_closedBall.measurableSet
    refine ((hBi.comp_sub_left x).norm.const_mul C).mono'
      ((hBi.comp_sub_left x).aestronglyMeasurable.mul hρ.aestronglyMeasurable)
      (ae_of_all _ fun y => ?_)
    rw [norm_mul, mul_comm C]
    by_cases hy : x - y ∈ B
    · refine mul_le_mul_of_nonneg_left (hC y ?_) (norm_nonneg _)
      rw [Metric.mem_closedBall, dist_eq_norm, ← norm_neg, neg_sub]
      exact mem_closedBall_zero_iff.1 hy
    · simp [Set.indicator_of_notMem hy]
  have hfar : Integrable fun y => Bᶜ.indicator K (x - y) * ρ y := by
    refine hi.bdd_mul (c := 1) ?_ (ae_of_all _ fun y => ?_)
    · have h := hK.aestronglyMeasurable.indicator
        (Metric.isClosed_closedBall (x := (0 : ℝ × ℝ)) (ε := 1)).measurableSet.compl
      exact h.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume x).quasiMeasurePreserving
    · by_cases hy : x - y ∈ Bᶜ
      · rw [Set.indicator_of_mem hy, Real.norm_eq_abs]
        rw [Set.mem_compl_iff, hB, mem_closedBall_zero_iff, not_le] at hy
        exact hb _ hy.le
      · simp [Set.indicator_of_notMem hy]
  refine (hnear.add hfar).congr (ae_of_all _ fun y => ?_)
  rw [Pi.add_apply, ← add_mul, Set.indicator_self_add_compl_apply]

/-- The integral of `x₁/|x|²` against a continuous integrable density converges. -/
theorem integrable_fst_div_sq_sub_mul {ρ : ℝ × ℝ → ℝ} (hρ : Continuous ρ) (hi : Integrable ρ)
    (x : ℝ × ℝ) :
    Integrable fun y => (x - y).1 / ((x - y).1 ^ 2 + (x - y).2 ^ 2) * ρ y :=
  integrable_kernel_sub_mul locallyIntegrable_fst_div_sq
    (fun z hz => (abs_div_sq_le z (norm_fst_le z)).trans (inv_le_one_of_one_le₀ hz)) hρ hi x

/-- The integral of `x₂/|x|²` against a continuous integrable density converges. -/
theorem integrable_snd_div_sq_sub_mul {ρ : ℝ × ℝ → ℝ} (hρ : Continuous ρ) (hi : Integrable ρ)
    (x : ℝ × ℝ) :
    Integrable fun y => (x - y).2 / ((x - y).1 ^ 2 + (x - y).2 ^ 2) * ρ y :=
  integrable_kernel_sub_mul locallyIntegrable_snd_div_sq
    (fun z hz => (abs_div_sq_le z (norm_snd_le z)).trans (inv_le_one_of_one_le₀ hz)) hρ hi x

/-- A continuous function on the plane whose second moment converges is integrable. -/
theorem integrable_of_integrable_sq_mul {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (h : Integrable fun x => (x.1 ^ 2 + x.2 ^ 2) * f x) : Integrable f := by
  set B := Metric.closedBall (0 : ℝ × ℝ) 1 with hB
  have hBi : Integrable (B.indicator fun x => ‖f x‖) :=
    (hf.norm.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).integrable_indicator
      Metric.isClosed_closedBall.measurableSet
  refine (hBi.add h.norm).mono' hf.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply, norm_mul (x.1 ^ 2 + x.2 ^ 2),
    Real.norm_of_nonneg (add_nonneg (sq_nonneg x.1) (sq_nonneg x.2))]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
    exact le_add_of_nonneg_right
      (mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (norm_nonneg _))
  rw [Set.indicator_of_notMem hx, zero_add]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  rw [hB, mem_closedBall_zero_iff, not_le, Prod.norm_def, lt_max_iff, Real.norm_eq_abs,
    Real.norm_eq_abs] at hx
  rcases hx with hx | hx
  · linarith [(one_lt_sq_iff_one_lt_abs x.1).2 hx, sq_nonneg x.2]
  · linarith [(one_lt_sq_iff_one_lt_abs x.2).2 hx, sq_nonneg x.1]

/-- The same with a continuous weight that grows at most like `1 + |x|²`. -/
theorem integrable_mul_of_abs_le_one_add_sq {w f : ℝ × ℝ → ℝ} (hw : Continuous w)
    (hb : ∀ x, |w x| ≤ 1 + (x.1 ^ 2 + x.2 ^ 2)) (hf : Continuous f)
    (h : Integrable fun x => (x.1 ^ 2 + x.2 ^ 2) * f x) :
    Integrable fun x => w x * f x := by
  refine ((integrable_of_integrable_sq_mul hf h).norm.add h.norm).mono'
    (hw.mul hf).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Pi.add_apply, norm_mul, norm_mul (x.1 ^ 2 + x.2 ^ 2),
    Real.norm_of_nonneg (add_nonneg (sq_nonneg x.1) (sq_nonneg x.2))]
  refine (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg (f x))).trans_eq ?_
  ring

end PhysicsMath.Mathematics
