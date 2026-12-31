module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The function `x / sin x`

It increases on `(0, π)`, starts like `1 + x²/6` and diverges at `π`. Pure analysis; no physical
assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter
open scoped Topology

theorem strictMonoOn_div_sin : StrictMonoOn (fun x => x / sin x) (Ioo 0 π) := by
  have s : ∀ x ∈ Ioo 0 π, sin x ≠ 0 := fun x hx => (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have d : ∀ x ∈ Ioo 0 π,
      HasDerivAt (fun x => x / sin x) ((1 * sin x - x * cos x) / sin x ^ 2) x :=
    fun x hx => (hasDerivAt_id x).div (hasDerivAt_sin x) (s x hx)
  refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun x hx => (d x hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioo] at hx
  rw [(d x hx).deriv, one_mul]
  refine div_pos ?_ (sq_pos_of_ne_zero (s x hx))
  -- `sin x - x cos x` increases from zero
  have mono : StrictMonoOn (fun x => sin x - x * cos x) (Icc 0 π) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by fun_prop) fun y hy => ?_
    rw [interior_Icc] at hy
    have h : HasDerivAt (fun x => sin x - x * cos x) (y * sin y) y :=
      ((hasDerivAt_sin y).sub ((hasDerivAt_id y).mul (hasDerivAt_cos y))).congr_deriv (by
        simp only [id_eq]
        ring)
    rw [h.deriv]
    exact mul_pos hy.1 (sin_pos_of_pos_of_lt_pi hy.1 hy.2)
  have := mono (left_mem_Icc.2 pi_pos.le) (Ioo_subset_Icc_self hx) hx.1
  simpa using this

/-- `x / sin x → 1` at `0`. -/
theorem tendsto_div_sin_zero : Tendsto (fun x => x / sin x) (𝓝[≠] 0) (𝓝 1) := by
  have h := (hasDerivAt_sin 0).tendsto_slope_zero
  rw [cos_zero] at h
  have := h.inv₀ one_ne_zero
  rw [inv_one] at this
  refine this.congr fun x => ?_
  rw [zero_add, sin_zero, sub_zero, smul_eq_mul, mul_inv, inv_inv, div_eq_mul_inv]

/-- `x / sin x = 1 + x²/6 + o(x²)`. -/
theorem tendsto_div_sin_sub_one_div_sq :
    Tendsto (fun x => (x / sin x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 6)) := by
  have cubic : Tendsto (fun x => (x - sin x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 6)) := by
    have zero : Tendsto (fun x : ℝ => x ^ 2 / 100) (𝓝[>] 0) (𝓝 0) := by
      have := ((continuous_pow 2).div_const (100 : ℝ)).tendsto (0 : ℝ)
      rw [zero_pow two_ne_zero, zero_div] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (Eventually.of_forall fun _ =>
      norm_nonneg _) ?_ zero)
    filter_upwards [Ioo_mem_nhdsGT one_pos] with x hx
    have x0 : 0 < x := hx.1
    have b := sin_bound (show |x| ≤ 1 by rw [abs_of_pos x0]; exact hx.2.le)
    rw [abs_of_pos x0] at b
    have x3 : 0 < x ^ 3 := pow_pos x0 3
    have e : (x - sin x) / x ^ 3 - 1 / 6 = -((sin x - (x - x ^ 3 / 6)) / x ^ 3) := by
      field_simp
      ring
    rw [norm_eq_abs, e, abs_neg, abs_div, abs_of_pos x3, div_le_iff₀ x3]
    exact b.trans_eq (by ring)
  have one := tendsto_div_sin_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have h := cubic.mul one
  rw [mul_one] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with x hx
  have s := (sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have x0 := hx.1.ne'
  field_simp

/-- `x / sin x` diverges at `π`. -/
theorem tendsto_div_sin_pi : Tendsto (fun x => x / sin x) (𝓝[<] π) atTop := by
  have s : Tendsto sin (𝓝[<] π) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have := continuous_sin.tendsto π
      rw [sin_pi] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    · filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx
      exact sin_pos_of_pos_of_lt_pi hx.1 hx.2
  simp only [div_eq_mul_inv]
  exact Tendsto.pos_mul_atTop pi_pos (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)
    (tendsto_inv_nhdsGT_zero.comp s)

end PhysicsMath.Mathematics
