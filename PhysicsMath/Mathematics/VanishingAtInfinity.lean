module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Functions on the line that vanish far away

A function with derivative `c f²` for a constant `c` is monotone, so it is zero if it vanishes on
both sides; and a continuous function that vanishes on both sides and is not zero has a point where
its absolute value is largest. Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_deriv_eq_const_mul_sq`
- `exists_isMaxOn_abs`
-/

@[expose] public section

open Filter
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function on the line that increases or decreases and vanishes far away on both sides is
zero. -/
theorem eq_zero_of_deriv_eq_const_mul_sq {W f : ℝ → ℝ} {c : ℝ}
    (hW : ∀ x, HasDerivAt W (c * f x ^ 2) x) (h0 : Tendsto W (cocompact ℝ) (𝓝 0)) (x : ℝ) :
    W x = 0 := by
  have hb : Tendsto W atBot (𝓝 0) := h0.mono_left atBot_le_cocompact
  have ht : Tendsto W atTop (𝓝 0) := h0.mono_left atTop_le_cocompact
  have d : Differentiable ℝ W := fun x => (hW x).differentiableAt
  rcases le_total 0 c with hc | hc
  · have m : Monotone W := monotone_of_deriv_nonneg d fun x => by
      rw [(hW x).deriv]
      exact mul_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto ht x) (m.le_of_tendsto hb x)
  · have m : Antitone W := antitone_of_deriv_nonpos d fun x => by
      rw [(hW x).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg hc (sq_nonneg _)
    exact le_antisymm (m.ge_of_tendsto hb x) (m.le_of_tendsto ht x)

/-- A function that tends to zero on both sides and is not zero has a point where its absolute
value is largest. -/
theorem exists_isMaxOn_abs {f : ℝ → ℝ} (hf : Continuous f) (h0 : f ≠ 0)
    (ht : Tendsto f atTop (𝓝 0)) (hb : Tendsto f atBot (𝓝 0)) :
    ∃ x₁, f x₁ ≠ 0 ∧ ∀ x, |f x| ≤ |f x₁| := by
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have h : ∀ᶠ x in cocompact ℝ, |f x| ≤ |f y| := by
    rw [cocompact_eq_atBot_atTop]
    have : ∀ l : Filter ℝ, Tendsto f l (𝓝 0) → ∀ᶠ x in l, |f x| ≤ |f y| := fun l hl => by
      have := hl.abs
      rw [abs_zero] at this
      exact this.eventually_le_const (abs_pos.2 hy)
    exact eventually_sup.2 ⟨this _ hb, this _ ht⟩
  obtain ⟨x₁, hx₁⟩ := hf.abs.exists_forall_ge' y h
  refine ⟨x₁, fun e => hy ?_, hx₁⟩
  have := hx₁ y
  rw [e, abs_zero] at this
  exact abs_nonpos_iff.1 this

end PhysicsMath.Mathematics
