module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Integrals over a window that moves with a parameter

The integral over `z ∈ [-1, 1]` of a continuous function `f(r, z)` restricted to the window
`z₁(r) ≤ z ≤ z₂(r)`: its value where the window lies inside `[-1, 1]`, and its continuity in `r`.
Pure mathematics; no physical assumption is used.

## Main results
- `integral_window_eq`: the integral over `[-1, 1]` as an integral between the clamped limits
- `continuousAt_integral_window`: continuity in the parameter
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Set Filter
open scoped Topology

/-- The nearest point of `[-1, 1]`. -/
def clampUnit (t : ℝ) : ℝ := max (-1) (min 1 t)

theorem continuous_clampUnit : Continuous clampUnit := by
  unfold clampUnit
  fun_prop

theorem clampUnit_of_mem {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : clampUnit t = t := by
  rw [clampUnit, min_eq_right ht.2, max_eq_right ht.1]

/-- **The window**: for `a ≤ b` the integral over `[-1, 1]` of `f` restricted to `[a, b]` is the
integral of `f` from the clamped `a` to the clamped `b`. -/
theorem integral_window_eq (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ z in (-1 : ℝ)..1, (if a ≤ z ∧ z ≤ b then f z else 0)
      = ∫ z in clampUnit a..clampUnit b, f z := by
  have hcl : clampUnit a ≤ clampUnit b := max_le_max le_rfl (min_le_min le_rfl hab)
  have hset : Icc (-1 : ℝ) 1 ∩ Icc a b = Icc (max (-1) a) (min 1 b) := Icc_inter_Icc
  have hleft : ∫ z in (-1 : ℝ)..1, (if a ≤ z ∧ z ≤ b then f z else 0)
      = ∫ z in Icc (max (-1) a) (min 1 b), f z := by
    rw [intervalIntegral.integral_of_le (by norm_num), ← integral_Icc_eq_integral_Ioc, ← hset,
      ← setIntegral_indicator measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun z _ => ?_
    by_cases hz : z ∈ Icc a b
    · rw [indicator_of_mem hz]
      exact ite_eq_left (mem_Icc.1 hz)
    · rw [indicator_of_notMem hz]
      exact ite_eq_right (mt mem_Icc.2 hz)
  rw [hleft, intervalIntegral.integral_of_le hcl, ← integral_Icc_eq_integral_Ioc]
  by_cases hne : max (-1) a ≤ min 1 b
  · have e1 : clampUnit a = max (-1) a := by
      rw [clampUnit, min_eq_right ((le_max_right _ _).trans (hne.trans (min_le_left _ _)))]
    have e2 : clampUnit b = min 1 b := max_eq_right ((le_max_left _ _).trans hne)
    rw [e1, e2]
  · have e1 : clampUnit a = clampUnit b := by
      refine le_antisymm hcl ?_
      rw [not_le] at hne
      rcases lt_max_iff.1 hne with h | h
      · have h' : b < -1 := by
          rcases min_lt_iff.1 h with h1 | h1
          · exact absurd h1 (by norm_num)
          · exact h1
        have : clampUnit b = -1 := max_eq_left ((min_le_right _ _).trans h'.le)
        rw [this]
        exact le_max_left _ _
      · have h' : 1 < a := by
          rcases min_lt_iff.1 h with h1 | h1
          · exact h1
          · exact absurd h1 (not_lt.2 hab)
        have : clampUnit a = 1 := by
          rw [clampUnit, min_eq_left h'.le, max_eq_right (by norm_num)]
        rw [this]
        exact max_le (by norm_num) (min_le_left _ _)
    rw [Icc_eq_empty hne, setIntegral_empty, e1, Icc_self, integral_singleton,
      measureReal_def, Real.volume_singleton, ENNReal.toReal_zero, zero_smul]

/-- **Continuity of the windowed integral** in a parameter. -/
theorem continuousAt_integral_window {f : ℝ → ℝ → ℝ} (hf : Continuous (Function.uncurry f))
    {z₁ z₂ : ℝ → ℝ} {q : ℝ} (h₁ : ContinuousAt z₁ q) (h₂ : ContinuousAt z₂ q)
    (h : ∀ᶠ r in 𝓝 q, z₁ r ≤ z₂ r) :
    ContinuousAt (fun r => ∫ z in (-1 : ℝ)..1, (if z₁ r ≤ z ∧ z ≤ z₂ r then f r z else 0)) q := by
  have hprim : Continuous fun v : ℝ × ℝ => ∫ z in (0 : ℝ)..v.2, f v.1 z :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (v : ℝ × ℝ) z => f v.1 z)
      (hf.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) continuous_snd
  have hint : ∀ r a b, IntervalIntegrable (f r) volume a b := fun r a b =>
    (hf.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  have h3 : ContinuousAt (fun r => (∫ z in (0 : ℝ)..clampUnit (z₂ r), f r z)
      - ∫ z in (0 : ℝ)..clampUnit (z₁ r), f r z) q :=
    (hprim.continuousAt.comp (continuousAt_id.prodMk
      (continuous_clampUnit.continuousAt.comp h₂))).sub
    (hprim.continuousAt.comp (continuousAt_id.prodMk
      (continuous_clampUnit.continuousAt.comp h₁)))
  refine h3.congr ?_
  filter_upwards [h] with r hr
  rw [integral_window_eq _ hr, intervalIntegral.integral_interval_sub_left (hint _ _ _)
    (hint _ _ _)]

end PhysicsMath.Mathematics
