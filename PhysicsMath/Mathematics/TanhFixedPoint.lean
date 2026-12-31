module

public import Mathlib.Topology.Order.IntermediateValue
public import PhysicsMath.Mathematics.Tanhc

/-!
# The equation `m = tanh (b m)`

For `b > 1` the equation has exactly one positive solution, and `m² / (b - 1) → 3` as `b → 1+`.
Pure analysis; no physical assumption is used.

## Main results
- `existsUnique_pos_eq_tanh`
- `tendsto_sq_div_sub_one`
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- For `m > 0` the equation `m = tanh (b m)` says `tanhc (b m) = 1/b`. -/
theorem eq_tanh_mul_iff_tanhc {b m : ℝ} (hb : b ≠ 0) (hm : m ≠ 0) :
    m = tanh (b * m) ↔ tanhc (b * m) = b⁻¹ := by
  rw [← mul_tanhc]
  constructor
  · intro h
    have h1 : b * tanhc (b * m) = 1 := mul_left_cancel₀ hm (by linear_combination -h)
    exact eq_inv_of_mul_eq_one_right h1
  · intro h
    rw [h, mul_comm b, mul_inv_cancel_right₀ hb]

/-- **For `b > 1` the equation `m = tanh (b m)` has exactly one positive solution.** -/
theorem existsUnique_pos_eq_tanh {b : ℝ} (hb : 1 < b) : ∃! m : ℝ, 0 < m ∧ m = tanh (b * m) := by
  have hb0 : 0 < b := one_pos.trans hb
  -- `tanhc u = tanh u / u` falls from `1` and is below `1/b` at `u = b`
  have h1 : tanhc b < b⁻¹ := by
    rw [tanhc_of_ne_zero hb0.ne', inv_eq_one_div]
    exact div_lt_div_of_pos_right (tanh_lt_one b) hb0
  have h2 : b⁻¹ < tanhc 0 := by
    rw [tanhc_zero]
    exact inv_lt_one_of_one_lt₀ hb
  obtain ⟨u, hu, he⟩ := intermediate_value_Ioo' hb0.le continuous_tanhc.continuousOn ⟨h1, h2⟩
  have hbu : b * (u / b) = u := mul_div_cancel₀ _ hb0.ne'
  have hm : 0 < u / b := div_pos hu.1 hb0
  refine ⟨u / b, ⟨hm, (eq_tanh_mul_iff_tanhc hb0.ne' hm.ne').2 (by rwa [hbu])⟩, fun m hm' => ?_⟩
  have h3 := (eq_tanh_mul_iff_tanhc hb0.ne' hm'.1.ne').1 hm'.2
  have h4 := strictAntiOn_tanhc.injOn (mul_pos hb0 hm'.1).le hu.1.le (h3.trans he.symm)
  rw [← h4, mul_div_cancel_left₀ _ hb0.ne']

/-- **The square root law**: the positive solution of `m = tanh (b m)` vanishes like
`√(3 (b - 1))` as `b → 1+`. -/
theorem tendsto_sq_div_sub_one {m : ℝ → ℝ} (h : ∀ b, 1 < b → 0 < m b ∧ m b = tanh (b * m b)) :
    Tendsto (fun b => m b ^ 2 / (b - 1)) (𝓝[>] 1) (𝓝 3) := by
  set u : ℝ → ℝ := fun b => b * m b with hu
  have hbpos : ∀ᶠ b in 𝓝[>] (1 : ℝ), 1 < b := self_mem_nhdsWithin
  have htanhc : ∀ b, 1 < b → tanhc (u b) = b⁻¹ := fun b hb =>
    (eq_tanh_mul_iff_tanhc (one_pos.trans hb).ne' (h b hb).1.ne').1 (h b hb).2
  have hupos : ∀ b, 1 < b → 0 < u b := fun b hb => mul_pos (one_pos.trans hb) (h b hb).1
  have hb1 : Tendsto (fun b : ℝ => b) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hinv : Tendsto (fun b : ℝ => b⁻¹) (𝓝[>] 1) (𝓝 1) := by
    simpa using hb1.inv₀ one_ne_zero
  -- `u → 0`
  have hu0 : Tendsto u (𝓝[>] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, hbpos.mono fun b hb => hupos b hb⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have h1 : tanhc ε < 1 := by
      have := strictAntiOn_tanhc self_mem_Ici hε.le hε
      rwa [tanhc_zero] at this
    filter_upwards [hbpos, hinv.eventually_const_lt h1] with b hb hlt
    rw [Real.dist_eq, sub_zero, abs_of_pos (hupos b hb)]
    rw [← htanhc b hb] at hlt
    exact (strictAntiOn_tanhc.lt_iff_gt hε.le (hupos b hb).le).1 hlt
  have hcube := (tendsto_tanh_sub_div_cube.comp hu0).neg
  rw [neg_neg] at hcube
  -- `(1 - tanhc u)/u² = (b - 1)/(b u²) → 1/3`
  have h3 := (hcube.mul hb1).inv₀ (by norm_num)
  have h4 := h3.div (hb1.pow 2) (by norm_num)
  have e : (1 / 3 * 1 : ℝ)⁻¹ / 1 ^ 2 = 3 := by norm_num
  rw [e] at h4
  refine h4.congr' ?_
  filter_upwards [hbpos] with b hb
  have hb0 : b ≠ 0 := (one_pos.trans hb).ne'
  have hm0 := (h b hb).1.ne'
  have hb1' : b - 1 ≠ 0 := (sub_pos.2 hb).ne'
  have ht : tanh (u b) = m b := (h b hb).2.symm
  simp only [Pi.div_apply, Function.comp_apply, ht]
  have e1 : -((m b - u b) / u b ^ 3) * b = (b - 1) / u b ^ 2 := by
    rw [hu]
    field_simp
    ring
  rw [e1, inv_div, hu]
  field_simp

end PhysicsMath.Mathematics
