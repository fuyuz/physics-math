module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bounds on `x coth x`

`1 + x²/3 - x⁴/45 ≤ x coth x ≤ 1 + x²/3` for `x > 0`, written without quotients, and
`(x coth x - 1 - x²/3)/x⁴ → -1/45` at `0`.

## Main results
- `mul_cosh_le_one_add_mul_sinh`, `one_add_sub_mul_sinh_le_mul_cosh`
- `tendsto_mul_coth_sub_div_pow_four`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real Set Filter
open scoped Topology

/-- A function with nonnegative derivative on `[0, ∞)` that vanishes at `0` is nonnegative. -/
private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Ici 0)
      (fun y _ => (hf y).continuousAt.continuousWithinAt) (fun y _ => (hf y).hasDerivWithinAt)
      (fun y hy => h y (interior_subset (s := Ici (0 : ℝ)) hy))
  have h1 := hm self_mem_Ici hx hx
  rwa [h0] at h1

/-- `x coth x ≤ 1 + x²/3`. -/
theorem mul_cosh_le_one_add_mul_sinh {x : ℝ} (hx : 0 ≤ x) :
    x * cosh x ≤ (1 + x ^ 2 / 3) * sinh x := by
  have h1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ x * cosh x - sinh x := fun x hx =>
    nonneg_of_deriv_nonneg (f := fun x => x * cosh x - sinh x) (f' := fun x => x * sinh x)
      (fun y => (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)
        ).congr_deriv (by simp only [id_eq]; ring)) (by simp)
      (fun y hy => mul_nonneg hy (sinh_nonneg_iff.2 hy)) hx
  refine sub_nonneg.1 (nonneg_of_deriv_nonneg
    (f := fun x => (1 + x ^ 2 / 3) * sinh x - x * cosh x)
    (f' := fun x => x / 3 * (x * cosh x - sinh x)) (fun y => ?_) (by simp)
    (fun y hy => mul_nonneg (by positivity) (h1 y hy)) hx)
  refine (((((hasDerivAt_pow 2 y).div_const 3).const_add 1).mul (hasDerivAt_sinh y)).sub
    ((hasDerivAt_id y).mul (hasDerivAt_cosh y))).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat]
  ring

/-- `1 + x²/3 - x⁴/45 ≤ x coth x`. -/
theorem one_add_sub_mul_sinh_le_mul_cosh {x : ℝ} (hx : 0 ≤ x) :
    (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x ≤ x * cosh x := by
  have hl : ∀ x : ℝ, 0 ≤ x → 0 ≤ (x ^ 2 - 7) * sinh x + 7 * x * cosh x := fun x hx =>
    nonneg_of_deriv_nonneg (f := fun x => (x ^ 2 - 7) * sinh x + 7 * x * cosh x)
      (f' := fun x => 9 * x * sinh x + x ^ 2 * cosh x)
      (fun y => ((((hasDerivAt_pow 2 y).sub_const 7).mul (hasDerivAt_sinh y)).add
        (((hasDerivAt_id y).const_mul 7).mul (hasDerivAt_cosh y))).congr_deriv
          (by simp only [id_eq, Nat.cast_ofNat]; ring)) (by simp)
      (fun y hy => add_nonneg (mul_nonneg (by positivity) (sinh_nonneg_iff.2 hy))
        (mul_nonneg (sq_nonneg y) (cosh_pos y).le)) hx
  have hk : ∀ x : ℝ, 0 ≤ x → 0 ≤ (15 + 4 * x ^ 2) * sinh x - (15 * x - x ^ 3) * cosh x :=
    fun x hx => nonneg_of_deriv_nonneg
      (f := fun x => (15 + 4 * x ^ 2) * sinh x - (15 * x - x ^ 3) * cosh x)
      (f' := fun x => x * ((x ^ 2 - 7) * sinh x + 7 * x * cosh x))
      (fun y => (((((hasDerivAt_pow 2 y).const_mul 4).const_add 15).mul (hasDerivAt_sinh y)).sub
        ((((hasDerivAt_id y).const_mul 15).sub (hasDerivAt_pow 3 y)).mul
          (hasDerivAt_cosh y))).congr_deriv
          (by simp only [id_eq, Nat.cast_ofNat, Pi.sub_apply]; ring)) (by simp)
      (fun y hy => mul_nonneg hy (hl y hy)) hx
  refine sub_nonneg.1 (nonneg_of_deriv_nonneg
    (f := fun x => x * cosh x - (1 + x ^ 2 / 3 - x ^ 4 / 45) * sinh x)
    (f' := fun x => x / 45 * ((15 + 4 * x ^ 2) * sinh x - (15 * x - x ^ 3) * cosh x))
    (fun y => ?_) (by simp) (fun y hy => mul_nonneg (by positivity) (hk y hy)) hx)
  refine (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub
    (((((hasDerivAt_pow 2 y).div_const 3).const_add 1).sub
      ((hasDerivAt_pow 4 y).div_const 45)).mul (hasDerivAt_sinh y))).congr_deriv ?_
  simp only [id_eq, Nat.cast_ofNat, Pi.sub_apply]
  ring

/-- `(x coth x - 1 - x²/3)/x⁴ → -1/45` for `x → 0` from above. -/
theorem tendsto_mul_coth_sub_div_pow_four :
    Tendsto (fun x => (x * (cosh x / sinh x) - 1 - x ^ 2 / 3) / x ^ 4) (𝓝[>] 0)
      (𝓝 (-(1 / 45))) := by
  have h0 : ∀ f : ℝ → ℝ, Continuous f → f 0 = 0 → Tendsto f (𝓝[>] 0) (𝓝 0) := fun f hf h => by
    have h1 := hf.tendsto 0
    rw [h] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < x := self_mem_nhdsWithin
  -- `sinh x / x → 1`
  have hs : Tendsto (fun x => sinh x / x) (𝓝[>] 0) (𝓝 1) := by
    have h := (hasDerivAt_sinh 0).tendsto_slope_zero_right
    rw [cosh_zero] at h
    refine h.congr fun t => ?_
    rw [zero_add, sinh_zero, sub_zero, smul_eq_mul, inv_mul_eq_div]
  -- `(x cosh x - sinh x)/x³ → 1/3`
  have h1 : Tendsto (fun x => (x * cosh x - sinh x) / x ^ 3) (𝓝[>] 0) (𝓝 (1 / 3)) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => x * sinh x)
      (g' := fun x => 3 * x ^ 2) (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_) (hpos.mono fun x hx => (by positivity))
      (h0 _ (by fun_prop) (by simp)) (h0 _ (by fun_prop) (by simp)) ?_
    · exact (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub (hasDerivAt_sinh y)).congr_deriv
        (by simp only [id_eq]; ring)
    · exact (hasDerivAt_pow 3 y).congr_deriv (by rw [Nat.cast_ofNat])
    · refine (hs.div_const 3).congr' (hpos.mono fun x hx => ?_)
      have := hx.ne'
      field_simp
  -- `(x cosh x - (1 + x²/3) sinh x)/x⁵ → -1/45`
  have h2 : Tendsto (fun x => (x * cosh x - (1 + x ^ 2 / 3) * sinh x) / x ^ 5) (𝓝[>] 0)
      (𝓝 (-(1 / 45))) := by
    refine HasDerivAt.lhopital_zero_nhdsGT (f' := fun x => -(x / 3 * (x * cosh x - sinh x)))
      (g' := fun x => 5 * x ^ 4) (Eventually.of_forall fun y => ?_)
      (Eventually.of_forall fun y => ?_) (hpos.mono fun x hx => (by positivity))
      (h0 _ (by fun_prop) (by simp)) (h0 _ (by fun_prop) (by simp)) ?_
    · refine (((hasDerivAt_id y).mul (hasDerivAt_cosh y)).sub
        ((((hasDerivAt_pow 2 y).div_const 3).const_add 1).mul (hasDerivAt_sinh y))).congr_deriv ?_
      simp only [id_eq, Nat.cast_ofNat]
      ring
    · exact (hasDerivAt_pow 5 y).congr_deriv (by rw [Nat.cast_ofNat])
    · have h := h1.const_mul (-(1 / 15))
      rw [show -(1 / 15) * (1 / 3) = -(1 / 45 : ℝ) by norm_num] at h
      refine h.congr' (hpos.mono fun x hx => ?_)
      have := hx.ne'
      field_simp
      ring
  have h := h2.div hs one_ne_zero
  rw [div_one] at h
  refine h.congr' (hpos.mono fun x hx => ?_)
  have := hx.ne'
  have := (sinh_pos_iff.2 hx).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

end PhysicsMath.Mathematics
