module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exp
public import PhysicsMath.Mathematics.HalfLineODE

/-!
# The logistic equation

`y' = y (a - b y)` with `b > 0`: a solution with `y 0 > 0` tends to `a/b` if `a > 0`, and to `0` if
`a ≤ 0`. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_logistic_of_pos`, `tendsto_logistic_zero`
-/

@[expose] public section

open Set Real Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a b : ℝ} {y : ℝ → ℝ}

/-- A solution of the logistic equation is its start times an exponential. -/
private theorem logistic_eq_mul_exp
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y t * (a - b * y t)) (Ici 0) t) {t : ℝ}
    (ht : 0 ≤ t) : y t = y 0 * exp (∫ s in (0 : ℝ)..t, (a - b * y (max s 0))) :=
  eq_mul_exp_of_hasDerivWithinAt (c := fun s => a - b * y s) (w := y)
    (continuousOn_const.sub (continuousOn_const.mul fun s hs => (h s hs).continuousWithinAt))
    (fun s hs => (h s hs).congr_deriv (mul_comm _ _)) ht

/-- The inverse of a positive solution obeys a linear equation. -/
private theorem hasDerivWithinAt_inv_logistic
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y t * (a - b * y t)) (Ici 0) t) (h0 : 0 < y 0)
    {t : ℝ} (ht : 0 ≤ t) :
    0 < y t ∧ HasDerivWithinAt (fun s => (y s)⁻¹) (b - a * (y t)⁻¹) (Ici 0) t := by
  have hp : 0 < y t := by
    rw [logistic_eq_mul_exp h ht]
    exact mul_pos h0 (exp_pos _)
  refine ⟨hp, ((h t ht).fun_inv hp.ne').congr_deriv ?_⟩
  have := hp.ne'
  field_simp
  ring

/-- **Growth**: for `a > 0` a positive solution tends to `a/b`. -/
theorem tendsto_logistic_of_pos (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y t * (a - b * y t)) (Ici 0) t) (h0 : 0 < y 0) :
    Tendsto y atTop (𝓝 (a / b)) := by
  have hz : ∀ t, 0 ≤ t → (y t)⁻¹ = b / a + ((y 0)⁻¹ - b / a) * exp (-(a * t)) := by
    intro t ht
    have hd : ∀ s ∈ Ici (0 : ℝ), HasDerivWithinAt (fun s => (y s)⁻¹ - b / a)
        (-a * ((y s)⁻¹ - b / a)) (Ici 0) s := fun s hs => by
      refine ((hasDerivWithinAt_inv_logistic h h0 hs).2.sub_const _).congr_deriv ?_
      have := ha.ne'
      field_simp
      ring
    have := eq_mul_exp_of_hasDerivWithinAt (c := fun _ => -a) continuousOn_const hd ht
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_neg, mul_comm t] at this
    linarith
  have hlim : Tendsto (fun t => b / a + ((y 0)⁻¹ - b / a) * exp (-(a * t))) atTop (𝓝 (b / a)) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop ha)).const_mul ((y 0)⁻¹ - b / a)
    rw [mul_zero] at this
    simpa using this.const_add (b / a)
  have := hlim.inv₀ (div_pos hb ha).ne'
  rw [inv_div] at this
  refine this.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← hz t ht, inv_inv]

/-- **Decay**: for `a ≤ 0` a nonnegative solution tends to `0`. -/
theorem tendsto_logistic_zero (ha : a ≤ 0) (hb : 0 < b)
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (y t * (a - b * y t)) (Ici 0) t) (h0 : 0 ≤ y 0) :
    Tendsto y atTop (𝓝 0) := by
  rcases h0.eq_or_lt with h0 | h0
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [logistic_eq_mul_exp h ht, ← h0, zero_mul]
  have hz := fun t (ht : (0 : ℝ) ≤ t) => hasDerivWithinAt_inv_logistic h h0 ht
  -- the inverse grows at least linearly
  have hm : MonotoneOn (fun t => (y t)⁻¹ - b * t) (Ici 0) := by
    have hd : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt (fun t => (y t)⁻¹ - b * t)
        (-a * (y t)⁻¹) (Ici 0) t := fun t ht => by
      refine ((hz t ht).2.sub ((hasDerivWithinAt_id t _).const_mul b)).congr_deriv ?_
      ring
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun t ht => (hd t ht).continuousWithinAt) (f' := fun t => -a * (y t)⁻¹)
      (fun t ht => ?_) fun t ht => ?_
    all_goals rw [interior_Ici] at ht
    · rw [interior_Ici]
      exact (hd t (le_of_lt ht)).mono Ioi_subset_Ici_self
    · exact mul_nonneg (neg_nonneg.2 ha) (inv_nonneg.2 (hz t (le_of_lt ht)).1.le)
  have hlim : Tendsto (fun t => (y t)⁻¹) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (y 0)⁻¹ (tendsto_id.const_mul_atTop hb))
    filter_upwards [eventually_ge_atTop 0] with t ht
    have := hm self_mem_Ici ht ht
    simp only [mul_zero, sub_zero] at this
    simp only [id_eq]
    linarith
  refine hlim.inv_tendsto_atTop.congr fun t => ?_
  rw [Pi.inv_apply, inv_inv]

end PhysicsMath.Mathematics
