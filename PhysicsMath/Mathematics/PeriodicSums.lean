module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Topology.Algebra.Module.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import PhysicsMath.Mathematics.SecondDifference

/-!
# Sums of a periodic function over two shifted grids

For a `C²` function of period `2π` the sums over the points `2πk/N` and over the points
`(2k+1)π/N` between them differ by at most a constant over `N`: their difference is half a sum of
`N` second differences. Pure analysis; no physical assumption is used.

## Main results
- `tendsto_sum_periodic_sub_shifted`: the difference tends to zero
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Finset Filter Real
open scoped Topology

variable {f : ℝ → ℝ}

/-- The difference of the two sums is bounded by the second derivative over `N`. -/
private theorem abs_sum_sub_shifted_le {f₁ f₂ : ℝ → ℝ} {M : ℝ}
    (hf : ∀ x, HasDerivAt f (f₁ x) x) (hf₁ : ∀ x, HasDerivAt f₁ (f₂ x) x) (hM : ∀ x, |f₂ x| ≤ M)
    (hper : Function.Periodic f (2 * π)) {N : ℕ} (hN : 0 < N) :
    |∑ k ∈ range N, f (2 * π * k / N) - ∑ k ∈ range N, f ((2 * k + 1) * π / N)|
      ≤ M * π ^ 2 / 2 / N := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set h : ℝ := π / N with hh
  have hh0 : 0 ≤ h := div_nonneg pi_pos.le (Nat.cast_nonneg _)
  -- the points to the left of the grid are those to the right, by periodicity
  have hshift : ∑ k ∈ range N, f (2 * π * k / N - h)
      = ∑ k ∈ range N, f ((2 * k + 1) * π / N) := by
    set g : ℕ → ℝ := fun k => f (2 * π * k / N - h) with hg
    have h1 : g N = g 0 := by
      have h2 : 2 * π * (N : ℝ) / N - h = (2 * π * (0 : ℕ) / N - h) + 2 * π := by
        rw [Nat.cast_zero, mul_zero, zero_div, mul_div_assoc, div_self hN', mul_one]
        ring
      simp only [hg]
      rw [h2, hper]
    have h3 : ∑ k ∈ range N, g (k + 1) = ∑ k ∈ range N, g k := by
      have h4 := (sum_range_succ' g N).symm.trans (sum_range_succ g N)
      rw [h1] at h4
      exact add_right_cancel h4
    rw [← h3]
    refine sum_congr rfl fun k _ => congrArg f ?_
    rw [hh]
    push_cast
    ring
  have hplus : ∀ k : ℕ, (2 * (k : ℝ) + 1) * π / N = 2 * π * k / N + h := fun k => by
    rw [hh]
    ring
  have hsecond : ∀ x : ℝ, |f (x + h) + f (x - h) - 2 * f x| ≤ M * h ^ 2 := by
    intro x
    have hc : ∀ y : ℝ, HasDerivAt (fun s => x + s) 1 y := fun y => (hasDerivAt_id y).const_add x
    have h := abs_second_difference_le (g := fun s => f (x + s)) (g₁ := fun s => f₁ (x + s))
      (g₂ := fun s => f₂ (x + s)) (M := M) (h := h)
      (fun y => ((hf _).comp y (hc y)).congr_deriv (mul_one _))
      (fun y => ((hf₁ _).comp y (hc y)).congr_deriv (mul_one _)) (fun y => hM _) hh0
    simpa only [add_zero, ← sub_eq_add_neg] using h
  have htwo : 2 * (∑ k ∈ range N, f (2 * π * k / N) - ∑ k ∈ range N, f ((2 * k + 1) * π / N))
      = -∑ k ∈ range N, (f (2 * π * k / N + h) + f (2 * π * k / N - h)
          - 2 * f (2 * π * k / N)) := by
    rw [sum_sub_distrib, sum_add_distrib, hshift, ← mul_sum,
      sum_congr rfl fun k (_ : k ∈ range N) => congrArg f (hplus k).symm]
    ring
  have hbound : |∑ k ∈ range N, (f (2 * π * k / N + h) + f (2 * π * k / N - h)
      - 2 * f (2 * π * k / N))| ≤ N * (M * h ^ 2) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ fun k _ => hsecond _).trans_eq ?_
    rw [card_range, nsmul_eq_mul]
  have hfinal : (N : ℝ) * (M * h ^ 2) = 2 * (M * π ^ 2 / 2 / N) := by
    rw [hh]
    field_simp
  rw [← abs_neg, ← htwo, abs_mul, abs_two, hfinal] at hbound
  linarith

/-- **The sums over two shifted grids have the same limit**, even without the factor `1/N`: for a
`C²` function of period `2π`, `∑_k f (2πk/N) - ∑_k f ((2k+1)π/N) → 0`. -/
theorem tendsto_sum_periodic_sub_shifted (hf : ContDiff ℝ 2 f)
    (hper : Function.Periodic f (2 * π)) :
    Tendsto (fun N : ℕ => ∑ k ∈ range N, f (2 * π * k / N)
      - ∑ k ∈ range N, f ((2 * k + 1) * π / N)) atTop (𝓝 0) := by
  have hf2 : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
  have h1 := (contDiff_succ_iff_deriv.mp hf2).2.2
  have hcont : Continuous (deriv (deriv f)) := (contDiff_one_iff_deriv.mp h1).2
  have hperiodic : ∀ {g : ℝ → ℝ}, Function.Periodic g (2 * π) →
      Function.Periodic (deriv g) (2 * π) := fun {g} hg x => by
    rw [← deriv_comp_add_const g (2 * π) x, funext hg]
  obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp
    ((hperiodic (hperiodic hper)).isBounded_of_continuous two_pi_pos.ne' hcont)
  refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat (M * π ^ 2 / 2))
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact abs_sum_sub_shifted_le
    (fun x => (hf.differentiable two_ne_zero x).hasDerivAt)
    (fun x => (h1.differentiable one_ne_zero x).hasDerivAt)
    (fun x => hM _ (Set.mem_range_self x)) hper hN

end PhysicsMath.Mathematics
