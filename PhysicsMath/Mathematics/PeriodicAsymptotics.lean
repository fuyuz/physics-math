module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Periodic functions at large times

Two periodic functions whose difference tends to zero are equal, whatever their periods are, and
the integral over a window of fixed length of a function that tends to zero tends to zero. Pure
analysis; no physical assumption is used.

## Main results
- `eq_of_periodic_of_tendsto_sub`
- `tendsto_intervalIntegral_window`
-/

@[expose] public section

open Filter Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E]

/-- Two periodic functions, with any two positive periods, whose difference tends to zero are
equal. -/
theorem eq_of_periodic_of_tendsto_sub {f g : ℝ → E} {T T' : ℝ} (hf : Function.Periodic f T)
    (hg : Function.Periodic g T') (hT : 0 < T) (hT' : 0 < T')
    (h : Tendsto (fun t => f t - g t) atTop (𝓝 0)) : f = g := by
  have shift : ∀ (t : ℝ) {S : ℝ}, 0 < S → Tendsto (fun n : ℕ => t + n * S) atTop atTop :=
    fun t S hS => tendsto_atTop_add_const_left _ t
      (tendsto_natCast_atTop_atTop.atTop_mul_const hS)
  have lim : ∀ t, Tendsto (fun n : ℕ => g (t + n * T)) atTop (𝓝 (f t)) := fun t => by
    have := (tendsto_const_nhds (x := f t)).sub (h.comp (shift t hT))
    rw [sub_zero] at this
    refine this.congr fun n => ?_
    rw [Function.comp_apply, (hf.nat_mul n) t, sub_sub_cancel]
  have hf' : Function.Periodic f T' := fun t => by
    refine tendsto_nhds_unique (lim (t + T')) ((lim t).congr fun n => ?_)
    rw [add_right_comm, hg]
  funext t
  have h0 : Tendsto (fun _ : ℕ => f t - g t) atTop (𝓝 0) := by
    refine (h.comp (shift t hT')).congr fun n => ?_
    rw [Function.comp_apply, (hf'.nat_mul n) t, (hg.nat_mul n) t]
  exact sub_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds h0)

/-- The integral over `[s, s + T]` of a function that tends to zero tends to zero. -/
theorem tendsto_intervalIntegral_window [NormedSpace ℝ E] {g : ℝ → E}
    (h : Tendsto g atTop (𝓝 0)) (T : ℝ) :
    Tendsto (fun s => ∫ t in s..s + T, g t) atTop (𝓝 0) := by
  -- for `T < 0` the window is `[s + T, s]`
  suffices H : ∀ T : ℝ, 0 ≤ T → Tendsto (fun s => ∫ t in s..s + T, g t) atTop (𝓝 0) by
    rcases le_total 0 T with hT | hT
    · exact H T hT
    have h1 := (H (-T) (neg_nonneg.2 hT)).comp (tendsto_atTop_add_const_right atTop T tendsto_id)
    have e : (fun s => ∫ t in s..s + T, g t)
        = fun s => -∫ t in (s + T)..(s + T + -T), g t := funext fun s => by
      rw [add_neg_cancel_right, intervalIntegral.integral_symm]
    rw [e, ← neg_zero]
    exact h1.neg
  intro T hT
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h (ε / (T + 1)) (by positivity)
  refine ⟨N, fun s hs => ?_⟩
  have hb : ‖∫ t in s..s + T, g t‖ ≤ ε / (T + 1) * |s + T - s| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
    rw [Set.uIoc_of_le (le_add_of_nonneg_right hT)] at ht
    simpa using (hN t (hs.trans ht.1.le)).le
  rw [add_sub_cancel_left, abs_of_nonneg hT] at hb
  rw [dist_zero_right]
  refine hb.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (lt_add_one T) hε

end PhysicsMath.Mathematics
