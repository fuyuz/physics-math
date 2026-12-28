module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Module
public import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# The radial retraction onto a ball

In a real normed space the map that shrinks a vector radially until it lies in the closed ball of
radius `R` is Lipschitz. No physical assumption is used.

## Main results
- `norm_radialRetraction_le`, `radialRetraction_of_norm_le`
- `lipschitzWith_radialRetraction`: it is Lipschitz with constant `2`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}

/-- The **radial retraction** onto the closed ball of radius `R`: `v ↦ (R / max R ‖v‖) v`. -/
noncomputable def radialRetraction (R : ℝ) (v : E) : E := (R / max R ‖v‖) • v

theorem norm_radialRetraction_le (hR : 0 < R) (v : E) : ‖radialRetraction R v‖ ≤ R := by
  have hm : 0 < max R ‖v‖ := lt_max_of_lt_left hR
  rw [radialRetraction, norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hm.le),
    div_mul_eq_mul_div, div_le_iff₀ hm]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hR.le

theorem radialRetraction_of_norm_le (hR : 0 < R) {v : E} (hv : ‖v‖ ≤ R) :
    radialRetraction R v = v := by
  rw [radialRetraction, max_eq_left hv, div_self hR.ne', one_smul]

theorem lipschitzWith_radialRetraction (hR : 0 < R) :
    LipschitzWith 2 (radialRetraction R : E → E) := by
  refine LipschitzWith.of_dist_le_mul fun u v => ?_
  set a := max R ‖u‖ with ha
  set b := max R ‖v‖ with hb
  have ha0 : 0 < a := lt_max_of_lt_left hR
  have hb0 : 0 < b := lt_max_of_lt_left hR
  have h : radialRetraction R u - radialRetraction R v
      = (R / a) • (u - v) + (R / a - R / b) • v := by
    rw [radialRetraction, radialRetraction, ← ha, ← hb]
    module
  have h1 : ‖(R / a) • (u - v)‖ ≤ ‖u - v‖ := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le ha0.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one ha0).2 (le_max_left _ _))
  have h2 : ‖(R / a - R / b) • v‖ ≤ ‖u - v‖ := by
    have e : R / a - R / b = R / a * ((b - a) / b) := by
      have := ha0.ne'
      have := hb0.ne'
      field_simp
    have hab : |b - a| ≤ ‖u - v‖ := by
      rw [abs_sub_comm]
      refine (abs_max_sub_max_le_abs _ _ R |>.trans_eq' ?_).trans (abs_norm_sub_norm_le u v)
      rw [ha, hb, max_comm R, max_comm R]
    have hv : ‖v‖ / b ≤ 1 := (div_le_one hb0).2 (le_max_right _ _)
    have hRa : R / a ≤ 1 := (div_le_one ha0).2 (le_max_left _ _)
    rw [norm_smul, e, Real.norm_eq_abs, abs_mul, abs_div (b - a), abs_of_pos hb0,
      abs_of_nonneg (div_nonneg hR.le ha0.le)]
    calc R / a * (|b - a| / b) * ‖v‖ = R / a * (|b - a| * (‖v‖ / b)) := by ring
      _ ≤ 1 * (‖u - v‖ * 1) := mul_le_mul hRa (mul_le_mul hab hv
          (div_nonneg (norm_nonneg _) hb0.le) (norm_nonneg _))
          (mul_nonneg (abs_nonneg _) (div_nonneg (norm_nonneg _) hb0.le)) zero_le_one
      _ = ‖u - v‖ := by ring
  rw [dist_eq_norm, dist_eq_norm, h, NNReal.coe_ofNat, two_mul]
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

end PhysicsMath.Mathematics
