module

public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# The kernels `x₁/|x|²` and `x₂/|x|²` of the plane

The components of the gradient of `log |x|` in `ℝ × ℝ` are locally integrable, since they are
bounded by the inverse of the norm and the plane has two dimensions.

## Main results
- `locallyIntegrable_fst_div_sq`, `locallyIntegrable_snd_div_sq`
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

end PhysicsMath.Mathematics
