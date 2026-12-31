module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# `arccos` next to the point `1`

`arccos s/√(1 - s) → √2` and `(√(1 - s²) - s arccos s)/(1 - s)^{3/2} → 2√2/3` as `s → 1` from below.
Pure analysis; no physical assumption is used.
-/

@[expose] public section

open Real Filter Set
open scoped Topology

namespace PhysicsMath.Mathematics

private theorem eventually_mem_Ioo_one : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT zero_lt_one

private theorem hasDerivAt_sqrt_one_sub {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun s => √(1 - s)) (-1 / (2 * √(1 - s))) s := by
  have h := ((hasDerivAt_id s).const_sub 1).sqrt (sub_pos.2 hs).ne'
  simpa using h

private theorem tendsto_zero_of_continuous {f : ℝ → ℝ} (hf : Continuous f) (h : f 1 = 0) :
    Tendsto f (𝓝[<] 1) (𝓝 0) :=
  h ▸ (hf.tendsto 1).mono_left nhdsWithin_le_nhds

theorem tendsto_arccos_div_sqrt_one_sub :
    Tendsto (fun s => arccos s / √(1 - s)) (𝓝[<] 1) (𝓝 (√2)) := by
  refine HasDerivAt.lhopital_zero_nhdsLT (f' := fun s => -(1 / √(1 - s ^ 2)))
    (g' := fun s => -1 / (2 * √(1 - s))) ?_ ?_ ?_
    (tendsto_zero_of_continuous continuous_arccos arccos_one)
    (tendsto_zero_of_continuous (by fun_prop) (by rw [sub_self, sqrt_zero])) ?_
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    exact hasDerivAt_arccos (by linarith [hs.1]) hs.2.ne
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    exact hasDerivAt_sqrt_one_sub hs.2
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    exact div_ne_zero (by norm_num) (mul_ne_zero two_ne_zero
      (sqrt_pos.2 (sub_pos.2 hs.2)).ne')
  have h : Tendsto (fun s : ℝ => 2 / √(1 + s)) (𝓝[<] 1) (𝓝 (2 / √(1 + 1))) := by
    refine (tendsto_const_nhds.div ((continuous_const.add continuous_id).sqrt.tendsto 1)
      ?_).mono_left nhdsWithin_le_nhds
    exact (sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 + 1)).ne'
  have e : (2 : ℝ) / √(1 + 1) = √2 := by
    rw [one_add_one_eq_two, div_eq_iff (sqrt_pos.2 two_pos).ne', mul_self_sqrt zero_le_two]
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_Ioo_one] with s hs
  have h1 : 0 < √(1 - s) := sqrt_pos.2 (sub_pos.2 hs.2)
  have h2 : 0 < √(1 + s) := sqrt_pos.2 (by linarith [hs.1])
  have h3 : √(1 - s ^ 2) = √(1 - s) * √(1 + s) := by
    rw [← sqrt_mul (sub_pos.2 hs.2).le]
    congr 1
    ring
  rw [h3]
  field_simp

theorem tendsto_sqrt_sub_mul_arccos_div :
    Tendsto (fun s => (√(1 - s ^ 2) - s * arccos s) / ((1 - s) * √(1 - s))) (𝓝[<] 1)
      (𝓝 (2 * √2 / 3)) := by
  refine HasDerivAt.lhopital_zero_nhdsLT (f' := fun s => -arccos s)
    (g' := fun s => -(3 / 2 * √(1 - s))) ?_ ?_ ?_
    (tendsto_zero_of_continuous (by fun_prop) (by simp [arccos_one]))
    (tendsto_zero_of_continuous (by fun_prop) (by rw [sub_self, zero_mul])) ?_
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    have h0 : 0 < 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
    have h1 := ((hasDerivAt_pow 2 s).const_sub 1).sqrt h0.ne'
    have h2 := (hasDerivAt_id s).mul (hasDerivAt_arccos (by linarith [hs.1]) hs.2.ne)
    refine (h1.sub h2).congr_deriv ?_
    have := (sqrt_pos.2 h0).ne'
    simp only [id]
    field_simp
    ring
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    refine (((hasDerivAt_id s).const_sub 1).mul (hasDerivAt_sqrt_one_sub hs.2)).congr_deriv ?_
    have h1 : 0 < √(1 - s) := sqrt_pos.2 (sub_pos.2 hs.2)
    have h2 := mul_self_sqrt (sub_pos.2 hs.2).le
    simp only [id]
    field_simp
    linear_combination h2
  · filter_upwards [eventually_mem_Ioo_one] with s hs
    exact neg_ne_zero.2 (mul_ne_zero (by norm_num) (sqrt_pos.2 (sub_pos.2 hs.2)).ne')
  have h := tendsto_arccos_div_sqrt_one_sub.const_mul (2 / 3)
  rw [div_mul_eq_mul_div] at h
  refine h.congr' ?_
  filter_upwards [eventually_mem_Ioo_one] with s hs
  have h1 : 0 < √(1 - s) := sqrt_pos.2 (sub_pos.2 hs.2)
  rw [neg_div_neg_eq]
  field_simp

end PhysicsMath.Mathematics
