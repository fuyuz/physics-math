module

public import PhysicsMath.Mathematics.Radius

/-!
# Distances from far away

For a unit vector `s` and `R → ∞`, `|R s - y| = R - s·y + o(1)`. Pure analysis; no physical
assumption is used.

## Main results
- `abs_radius_smul_sub_sub_le`: `| |R s - y| - R | ≤ |y|`
- `tendsto_radius_smul_sub_div`: `|R s - y|/R → 1`
- `tendsto_radius_smul_sub_sub`: `|R s - y| - R → -s·y`
-/

@[expose] public section

open Filter
open scoped Topology Matrix

namespace PhysicsMath.Mathematics

variable {d : ℕ} {s : Fin d → ℝ}

theorem radiusSq_smul_sub (hs : radius s = 1) (R : ℝ) (y : Fin d → ℝ) :
    radius (R • s - y) ^ 2 = R ^ 2 - 2 * R * (s ⬝ᵥ y) + radiusSq y := by
  have h1 : s ⬝ᵥ s = 1 := by rw [← radiusSq_eq_dotProduct, ← radius_sq, hs, one_pow]
  rw [radius_sq, radiusSq_eq_dotProduct, radiusSq_eq_dotProduct, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_comm y s, h1]
  simp only [smul_eq_mul]
  ring

theorem abs_radius_smul_sub_sub_le (hs : radius s = 1) {R : ℝ} (hR : 0 ≤ R) (y : Fin d → ℝ) :
    |radius (R • s - y) - R| ≤ radius y := by
  have h : radius (R • s) = R := by rw [radius_smul, hs, mul_one, abs_of_nonneg hR]
  have h1 := radius_add_le (R • s - y) y
  have h2 := radius_add_le (R • s) (-y)
  rw [sub_add_cancel, h] at h1
  rw [← sub_eq_add_neg, h, radius_neg] at h2
  rw [abs_le]
  constructor <;> linarith

theorem tendsto_radius_smul_sub_div (hs : radius s = 1) (y : Fin d → ℝ) :
    Tendsto (fun R => radius (R • s - y) / R) atTop (𝓝 1) := by
  have h : Tendsto (fun R => (radius (R • s - y) - R) / R) atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun R => radius y / R) ?_
      (tendsto_const_nhds.div_atTop tendsto_id)
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hR]
    exact div_le_div_of_nonneg_right (abs_radius_smul_sub_sub_le hs hR.le y) hR.le
  have h' := h.add_const 1
  rw [zero_add] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  field_simp
  ring

/-- **The path difference far away**: `|R s - y| - R → -s·y`. -/
theorem tendsto_radius_smul_sub_sub (hs : radius s = 1) (y : Fin d → ℝ) :
    Tendsto (fun R => radius (R • s - y) - R) atTop (𝓝 (-(s ⬝ᵥ y))) := by
  have h : Tendsto (fun R => (-2 * (s ⬝ᵥ y) + radiusSq y / R) / (radius (R • s - y) / R + 1))
      atTop (𝓝 ((-2 * (s ⬝ᵥ y) + 0) / (1 + 1))) :=
    ((tendsto_const_nhds.div_atTop tendsto_id).const_add _).div
      ((tendsto_radius_smul_sub_div hs y).add_const 1) (by norm_num)
  have e : (-2 * (s ⬝ᵥ y) + 0) / (1 + 1) = -(s ⬝ᵥ y) := by ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  have hden : 0 < radius (R • s - y) + R :=
    add_pos_of_nonneg_of_pos (radius_nonneg _) hR
  have h2 : (radius (R • s - y) - R) * (radius (R • s - y) + R)
      = -2 * R * (s ⬝ᵥ y) + radiusSq y := by
    linear_combination radiusSq_smul_sub hs R y
  have h3 : radius (R • s - y) / R + 1 ≠ 0 := by
    rw [div_add_one hR.ne']
    exact (div_pos hden hR).ne'
  rw [eq_comm, eq_div_iff h3]
  field_simp
  linear_combination h2

end PhysicsMath.Mathematics
