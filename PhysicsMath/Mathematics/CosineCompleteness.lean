module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.SineBasis

/-!
# Completeness of the sines and of the cosines for continuous functions

A continuous function on `[0, L]` whose integrals with all `sin(nπx/L)`, `n ≥ 1`, or with all
`cos(nπx/L)`, `n ≥ 0`, vanish is zero on `[0, L]`. The second statement follows from the first
for the antiderivative. No physical assumption is used.

## Main results
- `eqOn_zero_of_integral_sin_eq_zero`
- `eqOn_zero_of_integral_cos_eq_zero`
-/

@[expose] public section

open MeasureTheory Set Real Complex

namespace PhysicsMath.Mathematics

variable {L : ℝ} {g : ℝ → ℂ}

/-- **Completeness of the sines** for continuous functions. -/
theorem eqOn_zero_of_integral_sin_eq_zero (hL : 0 < L) (hg : Continuous g)
    (h : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, (Real.sin ((n + 1) * π * x / L) : ℂ) * g x = 0) :
    EqOn g 0 (Icc 0 L) := by
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) := inferInstance
  have hm : MemLp g 2 (volume.restrict (Ioc 0 L)) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg.continuousOn (s := Icc 0 L))
    refine MemLp.of_bound hg.aestronglyMeasurable C ?_
    exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hC x (Ioc_subset_Icc_self hx)
  have h0 := ae_eq_zero_of_integral_sin_eq_zero hL hm h
  rw [restrict_Ioc_eq_restrict_Icc] at h0
  exact Measure.eqOn_Icc_of_ae_eq volume hL.ne h0 hg.continuousOn continuousOn_const

/-- **Completeness of the cosines** for continuous functions. -/
theorem eqOn_zero_of_integral_cos_eq_zero (hL : 0 < L) (hg : Continuous g)
    (h : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, (Real.cos (n * π * x / L) : ℂ) * g x = 0) :
    EqOn g 0 (Icc 0 L) := by
  set G : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..x, g t with hG
  have hGd : ∀ x, HasDerivAt G (g x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun x => (hGd x).continuousAt
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hGL : G L = 0 := by simpa [hG] using h 0
  have hGz : EqOn G 0 (Icc 0 L) := by
    refine eqOn_zero_of_integral_sin_eq_zero hL hGc fun n => ?_
    set q : ℝ := (n + 1) * π / L with hq
    have hq0 : q ≠ 0 := by
      rw [hq]
      positivity
    have hcos : ∀ x : ℝ, HasDerivAt (fun x => ((-(Real.cos (q * x)) / q : ℝ) : ℂ))
        (Real.sin (q * x) : ℂ) x := by
      intro x
      have h1 := (((Real.hasDerivAt_cos (q * x)).comp x
        ((hasDerivAt_id' x).const_mul q)).neg.div_const q).ofReal_comp
      refine h1.congr_deriv ?_
      congr 1
      field_simp
    have parts := intervalIntegral.integral_deriv_mul_eq_sub (a := 0) (b := L)
      (u := fun x => ((-(Real.cos (q * x)) / q : ℝ) : ℂ)) (v := G)
      (u' := fun x => (Real.sin (q * x) : ℂ)) (v' := g) (fun x _ => hcos x) (fun x _ => hGd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hg.intervalIntegrable _ _)
    rw [hG0, hGL, mul_zero, mul_zero, sub_zero, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)] at parts
    have e1 : ∫ x in (0 : ℝ)..L, ((-(Real.cos (q * x)) / q : ℝ) : ℂ) * g x = 0 := by
      have e : ∀ x, ((-(Real.cos (q * x)) / q : ℝ) : ℂ) * g x
          = (-(q : ℂ)⁻¹) * ((Real.cos (((n + 1 : ℕ) : ℝ) * π * x / L) : ℂ) * g x) := by
        intro x
        have : ((n + 1 : ℕ) : ℝ) * π * x / L = q * x := by
          rw [hq]
          push_cast
          ring
        rw [this]
        push_cast
        ring
      simp only [e]
      rw [intervalIntegral.integral_const_mul, h (n + 1), mul_zero]
    rw [e1, add_zero] at parts
    rw [← parts]
    refine intervalIntegral.integral_congr fun x _ => ?_
    have : (n + 1) * π * x / L = q * x := by
      rw [hq]
      ring
    simp only [this]
  intro x hx
  have hd : EqOn g 0 (Ioo 0 L) := by
    intro y hy
    have : G =ᶠ[nhds y] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      exact hGz (Ioo_subset_Icc_self hz)
    exact (hGd y).unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq this)
  have := hd.closure hg continuous_const
  rw [closure_Ioo hL.ne] at this
  exact this hx

end PhysicsMath.Mathematics
