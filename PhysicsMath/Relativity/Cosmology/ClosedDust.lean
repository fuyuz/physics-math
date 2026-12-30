module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.InverseOnOpen
public import PhysicsMath.Relativity.Cosmology.Friedmann

/-!
# The closed universe of dust: the cycloid

For `k = 1` and dust the scale factor is a cycloid, `a = C (1 - cos θ)/2` at the time
`x⁰ = C (θ - sin θ)/2`, `0 < θ < 2π`. It solves `a'² + 1 = C/a` and Einstein's equation with
`ε = 3 C/(κ a³)`. It expands until `θ = π`, where `a = C`, and then contracts.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The symmetric form of the metric and pressureless matter.

## Main definitions
- `cycloidTime`, `closedDustScaleFactor`

## Main results
- `closedDustScaleFactor_cycloidTime`
- `deriv_closedDustScaleFactor_sq`: `a'² + 1 = C/a`
- `deriv_deriv_closedDustScaleFactor`: `a'' = -C/(2a²)`
- `satisfiesEinsteinEquation_closedDust`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §112
-/

@[expose] public section

open Set Real Filter Function PhysicsMath.Mathematics PhysicsMath.Relativity.General
open scoped Topology ContDiff

namespace PhysicsMath.Relativity.Cosmology

/-- The time `x⁰ = C (θ - sin θ)/2` of the closed dust universe as a function of the parameter
`θ`. -/
noncomputable def cycloidTime (C θ : ℝ) : ℝ := C / 2 * (θ - sin θ)

variable {C κ θ t : ℝ}

theorem one_sub_cos_pos (hθ : θ ∈ Ioo 0 (2 * π)) : 0 < 1 - cos θ := by
  refine sub_pos.2 (lt_of_le_of_ne (cos_le_one θ) fun h => ?_)
  have := (cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, pi_pos]) hθ.2).1 h
  exact hθ.1.ne' this

private theorem hasDerivAt_cycloidTime (C θ : ℝ) :
    HasDerivAt (cycloidTime C) (C / 2 * (1 - cos θ)) θ :=
  ((hasDerivAt_id θ).fun_sub (hasDerivAt_sin θ)).const_mul _

/-- `cycloidTime` is smooth and increasing on `(0, 2π)`. -/
theorem cycloidTime_properties (hC : 0 < C) :
    ContDiff ℝ ∞ (cycloidTime C) ∧ InjOn (cycloidTime C) (Ioo 0 (2 * π)) ∧
      ∀ θ ∈ Ioo 0 (2 * π), deriv (cycloidTime C) θ ≠ 0 := by
  have hpos : ∀ θ ∈ Ioo 0 (2 * π), 0 < C / 2 * (1 - cos θ) := fun θ hθ =>
    mul_pos (half_pos hC) (one_sub_cos_pos hθ)
  have hs : ContDiff ℝ ∞ (cycloidTime C) := contDiff_const.mul (contDiff_id.sub contDiff_sin)
  have hmono : StrictMonoOn (cycloidTime C) (Ioo 0 (2 * π)) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _) hs.continuous.continuousOn
      (fun θ _ => (hasDerivAt_cycloidTime C θ).hasDerivWithinAt)
      fun θ hθ => hpos θ (interior_subset hθ)
  refine ⟨hs, hmono.injOn, fun θ hθ => ?_⟩
  rw [(hasDerivAt_cycloidTime C θ).deriv]
  exact (hpos θ hθ).ne'

private noncomputable def parameter (C t : ℝ) : ℝ := invFunOn (cycloidTime C) (Ioo 0 (2 * π)) t

private theorem parameter_mem (ht : t ∈ cycloidTime C '' Ioo 0 (2 * π)) :
    parameter C t ∈ Ioo 0 (2 * π) :=
  invFunOn_mem ht

/-- The **scale factor of the closed dust universe**: the cycloid `a = C (1 - cos θ)/2` as a
function of `x⁰ = C (θ - sin θ)/2`, for `0 < θ < 2π`. -/
noncomputable def closedDustScaleFactor (C : ℝ) (hC : 0 < C) : ScaleFactor where
  times := cycloidTime C '' Ioo 0 (2 * π)
  isOpen_times :=
    have h := cycloidTime_properties hC
    isOpen_image_of_hasStrictDerivAt isOpen_Ioo
      (fun _ _ => h.1.contDiffAt.hasStrictDerivAt_deriv (by simp)) h.2.2
  toFun t := C / 2 * (1 - cos (invFunOn (cycloidTime C) (Ioo 0 (2 * π)) t))
  smooth :=
    have h := cycloidTime_properties hC
    contDiffOn_const.mul (contDiffOn_const.sub (contDiff_cos.comp_contDiffOn
      (contDiffOn_invFunOn isOpen_Ioo h.2.1 h.1.contDiffOn h.2.2)))
  pos _ ht := mul_pos (half_pos hC) (one_sub_cos_pos (invFunOn_mem ht))

/-- At the time `x⁰ = C (θ - sin θ)/2` the scale factor is `C (1 - cos θ)/2`. -/
theorem closedDustScaleFactor_cycloidTime (hC : 0 < C) (hθ : θ ∈ Ioo 0 (2 * π)) :
    (closedDustScaleFactor C hC).toFun (cycloidTime C θ) = C / 2 * (1 - cos θ) := by
  change C / 2 * (1 - cos (invFunOn (cycloidTime C) (Ioo 0 (2 * π)) (cycloidTime C θ))) = _
  rw [(cycloidTime_properties hC).2.1.leftInvOn_invFunOn hθ]

private theorem hasDerivAt_parameter (hC : 0 < C) (ht : t ∈ cycloidTime C '' Ioo 0 (2 * π)) :
    HasDerivAt (parameter C) (C / 2 * (1 - cos (parameter C t)))⁻¹ t := by
  have h := cycloidTime_properties hC
  have h1 := hasDerivAt_invFunOn isOpen_Ioo h.2.1
    (fun _ _ => h.1.contDiffAt.hasStrictDerivAt_deriv (by simp)) h.2.2 ht
  rwa [(hasDerivAt_cycloidTime C _).deriv] at h1

private theorem hasDerivAt_closedDust (hC : 0 < C) (ht : t ∈ (closedDustScaleFactor C hC).times) :
    HasDerivAt (closedDustScaleFactor C hC).toFun
      (sin (parameter C t) / (1 - cos (parameter C t))) t := by
  have h1 := (one_sub_cos_pos (parameter_mem ht)).ne'
  refine (((hasDerivAt_parameter hC ht).cos.const_sub 1).const_mul (C / 2)).congr_deriv ?_
  have := hC.ne'
  field_simp

/-- **The acceleration of the cycloid**: `a'' = -C/(2a²)`. -/
theorem deriv_deriv_closedDustScaleFactor (hC : 0 < C)
    (ht : t ∈ (closedDustScaleFactor C hC).times) :
    deriv (deriv (closedDustScaleFactor C hC).toFun) t
      = -C / (2 * (closedDustScaleFactor C hC).toFun t ^ 2) := by
  set a := closedDustScaleFactor C hC with ha
  have h1 := (one_sub_cos_pos (parameter_mem ht)).ne'
  have heq : deriv a.toFun =ᶠ[𝓝 t] fun s => sin (parameter C s) / (1 - cos (parameter C s)) :=
    eventuallyEq_of_mem (a.isOpen_times.mem_nhds ht) fun s hs =>
      (hasDerivAt_closedDust hC hs).deriv
  have hp := hasDerivAt_parameter hC ht
  have h := (hp.sin.fun_div (hp.cos.const_sub 1) h1)
  rw [(h.congr_of_eventuallyEq heq).deriv]
  change _ = -C / (2 * (C / 2 * (1 - cos (parameter C t))) ^ 2)
  have := hC.ne'
  have h2 := sin_sq_add_cos_sq (parameter C t)
  field_simp
  linear_combination (-1 : ℝ) * h2

/-- **The first integral of the cycloid**: `a'² + 1 = C/a`. -/
theorem deriv_closedDustScaleFactor_sq (hC : 0 < C)
    (ht : t ∈ (closedDustScaleFactor C hC).times) :
    deriv (closedDustScaleFactor C hC).toFun t ^ 2 + 1
      = C / (closedDustScaleFactor C hC).toFun t := by
  have h1 := (one_sub_cos_pos (parameter_mem ht)).ne'
  rw [(hasDerivAt_closedDust hC ht).deriv]
  change _ = C / (C / 2 * (1 - cos (parameter C t)))
  have := hC.ne'
  have h2 := sin_sq_add_cos_sq (parameter C t)
  field_simp
  linear_combination h2

/-- The expansion stops at `θ = π`. -/
theorem deriv_closedDustScaleFactor_turnaround (hC : 0 < C) :
    deriv (closedDustScaleFactor C hC).toFun (cycloidTime C π) = 0 := by
  have hπ : π ∈ Ioo 0 (2 * π) := ⟨pi_pos, by linarith [pi_pos]⟩
  rw [(hasDerivAt_closedDust hC (mem_image_of_mem _ hπ)).deriv, parameter,
    (cycloidTime_properties hC).2.1.leftInvOn_invFunOn hπ, sin_pi, zero_div]

/-- **The closed dust universe solves Einstein's equation** with `k = 1`, `ε = 3 C/(κ a³)` and
`p = 0`. -/
theorem satisfiesEinsteinEquation_closedDust (hC : 0 < C) (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (flrwMetric (closedDustScaleFactor C hC) 1) 0 κ
      (comovingFluid (closedDustScaleFactor C hC) 1
        (fun t => 3 * C / (κ * (closedDustScaleFactor C hC).toFun t ^ 3)) fun _ => 0) := by
  refine satisfiesEinsteinEquation_flrwMetric_iff.2 fun t ht => ?_
  have ha := (closedDustScaleFactor C hC).ne_zero ht
  have h1 := deriv_closedDustScaleFactor_sq hC ht
  have h2 := deriv_deriv_closedDustScaleFactor hC ht
  constructor
  · rw [h1]
    field_simp
    ring
  · rw [h1, h2, mul_zero, neg_zero]
    field_simp
    ring

end PhysicsMath.Relativity.Cosmology
