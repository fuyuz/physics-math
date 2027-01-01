module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Fixed points of a map of the line: attraction and repulsion

The derivative at a fixed point decides: orbits that start near a fixed point with `|g'| < 1`
tend to it, and an orbit can only tend to a fixed point with `|g'| > 1` by hitting it. Without a
derivative: every orbit of an increasing map of a closed interval into itself converges. Pure
mathematics; no physical assumption is used.

## Main results
- `eventually_tendsto_iterate_of_abs_deriv_lt_one`
- `exists_iterate_eq_of_tendsto_of_one_lt_abs_deriv`
- `exists_tendsto_iterate_of_monotoneOn`
-/

@[expose] public section

open Filter Function
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g : ℝ → ℝ} {p m : ℝ}

/-- **An attracting fixed point**: if `|g' p| < 1`, every orbit that starts near `p` tends to
`p`. -/
theorem eventually_tendsto_iterate_of_abs_deriv_lt_one (hp : g p = p) (hg : HasDerivAt g m p)
    (hm : |m| < 1) : ∀ᶠ x in 𝓝 p, Tendsto (fun n => g^[n] x) atTop (𝓝 p) := by
  obtain ⟨c, hmc, hc1⟩ := exists_between hm
  have hc0 : 0 ≤ c := (abs_nonneg m).trans hmc.le
  have hnear : ∀ᶠ x in 𝓝 p, |g x - p| ≤ c * |x - p| := by
    have h := (hasDerivAt_iff_isLittleO.1 hg).def (sub_pos.2 hmc)
    filter_upwards [h] with x hx
    rw [hp, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hx
    have h1 := abs_sub_abs_le_abs_sub (g x - p) ((x - p) * m)
    rw [abs_mul] at h1
    linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  filter_upwards [Metric.ball_mem_nhds p hδ] with x hx
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have h : ∀ n, |g^[n] x - p| ≤ c ^ n * |x - p| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hlt : |g^[n] x - p| < δ :=
        (ih.trans (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hc0 hc1.le))).trans_lt hx
      rw [iterate_succ_apply', pow_succ', mul_assoc]
      exact (hball (by rwa [Real.dist_eq])).trans (mul_le_mul_of_nonneg_left ih hc0)
  have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0 hc1).mul_const |x - p|
  rw [zero_mul] at h0
  exact tendsto_iff_norm_sub_tendsto_zero.2
    (squeeze_zero (fun _ => norm_nonneg _) h h0)

/-- **A repelling fixed point**: if `|g' p| > 1`, an orbit that tends to `p` hits `p`. -/
theorem exists_iterate_eq_of_tendsto_of_one_lt_abs_deriv (hp : g p = p) (hg : HasDerivAt g m p)
    (hm : 1 < |m|) {x : ℝ} (hx : Tendsto (fun n => g^[n] x) atTop (𝓝 p)) :
    ∃ n, g^[n] x = p := by
  have hfar : ∀ᶠ y in 𝓝 p, |y - p| ≤ |g y - p| := by
    have h := (hasDerivAt_iff_isLittleO.1 hg).def (sub_pos.2 hm)
    filter_upwards [h] with y hy
    rw [hp, Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at hy
    have h1 := abs_sub_abs_le_abs_sub ((y - p) * m) (g y - p)
    rw [abs_sub_comm ((y - p) * m), abs_mul] at h1
    linarith
  by_contra hne
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually hfar)
  have hmono : ∀ k, |g^[N] x - p| ≤ |g^[N + k] x - p| := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      refine ih.trans ((hN (N + k) (Nat.le_add_right N k)).trans_eq ?_)
      rw [← add_assoc, iterate_succ_apply' g (N + k)]
  have h0 : Tendsto (fun k => |g^[N + k] x - p|) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.1 hx).comp (tendsto_add_atTop_nat N)
    simpa only [Real.norm_eq_abs, Function.comp_def, add_comm N] using this
  have h1 := ge_of_tendsto' h0 hmono
  exact hne ⟨N, sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm h1 (abs_nonneg _)))⟩

/-- **Every orbit of an increasing map of a closed interval into itself converges.** -/
theorem exists_tendsto_iterate_of_monotoneOn {a b z : ℝ} (hg : MonotoneOn g (Set.Icc a b))
    (hm : Set.MapsTo g (Set.Icc a b) (Set.Icc a b)) (hz : z ∈ Set.Icc a b) :
    ∃ c, Tendsto (fun n => g^[n] z) atTop (𝓝 c) := by
  have hmem : ∀ n, g^[n] z ∈ Set.Icc a b := fun n => hm.iterate n hz
  have hb : Set.range (fun n => g^[n] z) ⊆ Set.Icc a b := Set.range_subset_iff.2 hmem
  have hstep : ∀ n, g^[n + 1] z = g (g^[n] z) := fun n => iterate_succ_apply' g n z
  rcases le_total z (g z) with h | h
  · have hmono : Monotone fun n => g^[n] z := monotone_nat_of_le_succ fun n => by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [hstep n] at ih
        rw [hstep (n + 1), hstep n]
        exact hg (hmem n) (hm (hmem n)) ih
    exact ⟨_, tendsto_atTop_ciSup hmono (bddAbove_Icc.mono hb)⟩
  · have hanti : Antitone fun n => g^[n] z := antitone_nat_of_succ_le fun n => by
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [hstep n] at ih
        rw [hstep (n + 1), hstep n]
        exact hg (hm (hmem n)) (hmem n) ih
    exact ⟨_, tendsto_atTop_ciInf hanti (bddBelow_Icc.mono hb)⟩

end PhysicsMath.Mathematics
