module

public import Mathlib.Analysis.Normed.Algebra.Exponential

/-!
# The exponential to second order in a small parameter

Pure analysis; no physical assumption is used.

## Main results
- `tendsto_exp_second_order`: `exp (s X + s² Y) = 1 + s X + s² (Y + X²/2) + o(s²)`
-/

@[expose] public section

open NormedSpace Filter Asymptotics
open scoped Topology Nat

namespace PhysicsMath.Mathematics

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]

/-- `exp y = 1 + y + y²/2 + O(‖y‖³)`. -/
private theorem isBigO_exp_sub :
    (fun y : 𝔸 => exp y - (1 + y + (2 : ℂ)⁻¹ • y ^ 2)) =O[𝓝 0] fun y => ‖y‖ ^ 3 := by
  have h := (exp_hasFPowerSeriesAt_zero (𝕂 := ℂ) (𝔸 := 𝔸)).isBigO_sub_partialSum_pow 3
  refine h.congr_left fun y => ?_
  rw [zero_add]
  simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ, expSeries_apply_eq,
    Nat.factorial]

/-- **Second order expansion** of `exp (s X + s² Y)` for noncommuting `X`, `Y`. -/
theorem tendsto_exp_second_order (X Y : 𝔸) :
    Tendsto (fun s : ℝ => ((s : ℂ) ^ 2)⁻¹ •
        (exp ((s : ℂ) • X + (s : ℂ) ^ 2 • Y) - 1 - (s : ℂ) • X)) (𝓝[≠] 0)
      (𝓝 (Y + (2 : ℂ)⁻¹ • X ^ 2)) := by
  set a : ℝ → 𝔸 := fun s => (s : ℂ) • X + (s : ℂ) ^ 2 • Y with ha
  have ha0 : Tendsto a (𝓝[≠] 0) (𝓝 0) := by
    have h : Continuous a := by fun_prop
    have h0 := h.tendsto 0
    rw [show a 0 = 0 by simp [ha]] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have haO : a =O[𝓝[≠] 0] fun s : ℝ => s := by
    have h : a = fun s : ℝ => (s : ℂ) • (X + (s : ℂ) • Y) := by
      funext s
      change (s : ℂ) • X + (s : ℂ) ^ 2 • Y = _
      rw [smul_add, smul_smul, ← pow_two]
    have hb : (fun s : ℝ => X + (s : ℂ) • Y) =O[𝓝[≠] 0] fun _ => (1 : ℝ) := by
      have hc : Continuous fun s : ℝ => X + (s : ℂ) • Y := by fun_prop
      exact ((hc.tendsto 0).mono_left nhdsWithin_le_nhds).isBigO_one ℝ
    have hs : (fun s : ℝ => (s : ℂ)) =O[𝓝[≠] 0] fun s : ℝ => s :=
      isBigO_of_le _ fun s => by rw [Complex.norm_real]
    rw [h]
    simpa using hs.smul hb
  have hR : Tendsto (fun s : ℝ => ((s : ℂ) ^ 2)⁻¹ • (exp (a s) - (1 + a s + (2 : ℂ)⁻¹ • a s ^ 2)))
      (𝓝[≠] 0) (𝓝 0) := by
    have h3 : (fun s => exp (a s) - (1 + a s + (2 : ℂ)⁻¹ • a s ^ 2)) =O[𝓝[≠] 0]
        fun s : ℝ => s ^ 3 :=
      (isBigO_exp_sub.comp_tendsto ha0).trans (haO.norm_left.pow 3)
    have h2 : (fun s : ℝ => s ^ 3) =o[𝓝[≠] 0] fun s : ℝ => s ^ 2 :=
      (isLittleO_pow_pow (by norm_num : 2 < 3)).mono nhdsWithin_le_nhds
    have h := (h3.trans_isLittleO h2).norm_norm.tendsto_div_nhds_zero
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (h.congr fun s => ?_)
    rw [norm_smul, norm_inv, norm_pow, norm_pow, Complex.norm_real, div_eq_inv_mul]
  have hP : Tendsto (fun s : ℝ => Y + (2 : ℂ)⁻¹ • (X + (s : ℂ) • Y) ^ 2) (𝓝[≠] 0)
      (𝓝 (Y + (2 : ℂ)⁻¹ • X ^ 2)) := by
    have hc : Continuous fun s : ℝ => Y + (2 : ℂ)⁻¹ • (X + (s : ℂ) • Y) ^ 2 := by fun_prop
    have h0 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    simpa using h0
  have h := hR.add hP
  rw [zero_add] at h
  refine h.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  have hs2 : (s : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs)
  have h1 : a s = (s : ℂ) • (X + (s : ℂ) • Y) := by
    change (s : ℂ) • X + (s : ℂ) ^ 2 • Y = _
    rw [smul_add, smul_smul, ← pow_two]
  have h2 : a s ^ 2 = (s : ℂ) ^ 2 • (X + (s : ℂ) • Y) ^ 2 := by rw [h1, smul_pow]
  have h3 : exp (a s) - 1 - (s : ℂ) • X = (exp (a s) - (1 + a s + (2 : ℂ)⁻¹ • a s ^ 2))
      + (s : ℂ) ^ 2 • (Y + (2 : ℂ)⁻¹ • (X + (s : ℂ) • Y) ^ 2) := by
    rw [h2, show a s = (s : ℂ) • X + (s : ℂ) ^ 2 • Y from rfl]
    module
  change _ = ((s : ℂ) ^ 2)⁻¹ • (exp (a s) - 1 - (s : ℂ) • X)
  rw [h3, smul_add, inv_smul_smul₀ hs2]

end PhysicsMath.Mathematics
