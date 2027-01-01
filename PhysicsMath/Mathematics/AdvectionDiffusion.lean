module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The equation `(D f')' = u f'` with a variable coefficient

With a constant `u ≠ 0` and a continuous `D > 0` every solution on an interval around `0` is
`f = C/u + (f(0) - C/u) exp(∫₀ˣ u/D)` with `C = u f(0) - D(0) f'(0)`.

## Main definitions
- `diffusionPhase u D x = ∫₀ˣ u/D`

## Main results
- `eq_of_advectionDiffusion`: the solutions
- `tendsto_diffusionPhase_atTop`, `tendsto_diffusionPhase_atBot`: for bounded `D` and `u > 0`
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- The exponent `∫₀ˣ u/D`. -/
noncomputable def diffusionPhase (u : ℝ) (D : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, u / D y

variable {u M x : ℝ} {D f g : ℝ → ℝ} {S : Set ℝ}

@[simp]
theorem diffusionPhase_zero (u : ℝ) (D : ℝ → ℝ) : diffusionPhase u D 0 = 0 :=
  intervalIntegral.integral_same

theorem hasDerivAt_diffusionPhase (u : ℝ) (hD : Continuous D) (hpos : ∀ x, 0 < D x) (x : ℝ) :
    HasDerivAt (diffusionPhase u D) (u / D x) x :=
  ((continuous_const.div hD fun y => (hpos y).ne').integral_hasStrictDerivAt 0 x).hasDerivAt

theorem diffusionPhase_const (u d x : ℝ) : diffusionPhase u (fun _ => d) x = u * x / d := by
  rw [diffusionPhase, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- A function whose derivative vanishes on a convex set is constant there. -/
private theorem eq_of_hasDerivAt_zero {h : ℝ → ℝ} {y : ℝ} (hS : Convex ℝ S)
    (hd : ∀ x ∈ S, HasDerivAt h 0 x) (hx : x ∈ S) (hy : y ∈ S) : h x = h y := by
  have := hS.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) (f := h) (f' := fun _ => 0)
    (fun z hz => (hd z hz).hasDerivWithinAt) (fun z _ => norm_zero.le) hy hx
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

/-- **The solutions of `(D f')' = u f'`** on a convex set that contains `0`: the current
`D f' - u f` is constant, and `f - C/u` is proportional to `exp(∫₀ˣ u/D)`. -/
theorem eq_of_advectionDiffusion (hu : u ≠ 0) (hD : Continuous D) (hpos : ∀ x, 0 < D x)
    (hS : Convex ℝ S) (h0 : (0 : ℝ) ∈ S) (hf : ∀ x ∈ S, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ S, HasDerivAt (fun y => D y * g y) (u * g x) x) (hx : x ∈ S) :
    f x = (u * f 0 - D 0 * g 0) / u
        + (f 0 - (u * f 0 - D 0 * g 0) / u) * Real.exp (diffusionPhase u D x) ∧
      D x * g x = u * f x - (u * f 0 - D 0 * g 0) := by
  set C := u * f 0 - D 0 * g 0 with hC
  have hcur : ∀ y ∈ S, D y * g y = u * f y - C := by
    intro y hy
    have := eq_of_hasDerivAt_zero (h := fun z => D z * g z - u * f z) hS
      (fun z hz => ((hg z hz).sub ((hf z hz).const_mul u)).congr_deriv (sub_self _)) hy h0
    rw [hC]
    linear_combination this
  refine ⟨?_, hcur x hx⟩
  have hd : ∀ y ∈ S,
      HasDerivAt (fun z => (f z - C / u) * Real.exp (-diffusionPhase u D z)) 0 y := by
    intro y hy
    refine (((hf y hy).sub_const _).mul
      (hasDerivAt_diffusionPhase u hD hpos y).neg.exp).congr_deriv ?_
    have hDy := (hpos y).ne'
    have e : g y = (u * f y - C) / D y := by
      rw [eq_div_iff hDy, mul_comm, hcur y hy]
    simp only [Pi.neg_apply]
    rw [e]
    field_simp
    ring
  have := eq_of_hasDerivAt_zero hS hd hx h0
  rw [diffusionPhase_zero, neg_zero, Real.exp_zero, mul_one, Real.exp_neg,
    ← div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _)] at this
  linear_combination this

theorem tendsto_diffusionPhase_atTop (hu : 0 < u) (hD : Continuous D) (hpos : ∀ x, 0 < D x)
    (hM : ∀ x, D x ≤ M) : Tendsto (diffusionPhase u D) atTop atTop := by
  have hM0 : 0 < M := (hpos 0).trans_le (hM 0)
  have hc : Continuous fun y => u / D y := continuous_const.div hD fun y => (hpos y).ne'
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (div_pos hu hM0))
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (intervalIntegrable_const (c := u / M)) (hc.intervalIntegrable 0 x)
    fun y _ => div_le_div_of_nonneg_left hu.le (hpos y) (hM y)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at h
  exact h

theorem tendsto_diffusionPhase_atBot (hu : 0 < u) (hD : Continuous D) (hpos : ∀ x, 0 < D x)
    (hM : ∀ x, D x ≤ M) : Tendsto (diffusionPhase u D) atBot atBot := by
  have hM0 : 0 < M := (hpos 0).trans_le (hM 0)
  have hc : Continuous fun y => u / D y := continuous_const.div hD fun y => (hpos y).ne'
  refine tendsto_atBot_mono' atBot ?_
    (tendsto_id.const_mul_atBot (div_pos hu hM0) : Tendsto (fun x => u / M * x) atBot atBot)
  filter_upwards [eventually_le_atBot 0] with x hx
  have h := intervalIntegral.integral_mono_on (μ := volume) hx
    (intervalIntegrable_const (c := u / M)) (hc.intervalIntegrable x 0)
    fun y _ => div_le_div_of_nonneg_left hu.le (hpos y) (hM y)
  rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul] at h
  rw [diffusionPhase, intervalIntegral.integral_symm]
  linear_combination h

end PhysicsMath.Mathematics
