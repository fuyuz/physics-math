module

public import PhysicsMath.Relativity.BlackHoles.Birkhoff

/-!
# The Schwarzschild solution as a spherically symmetric vacuum solution

The functions `e^ν = 1 - r_s/r = e^{-λ}` on `r > max(r_s, 0)` satisfy the hypotheses of Birkhoff's
theorem, for every real `r_s`, including negative ones.

## Physical assumptions
- Einstein's equation in the vacuum, `SatisfiesEinsteinEquation`, as in `Birkhoff.lean`.

## Main results
- `schwarzschildProfile rs`: these functions, for all times
- `satisfiesEinsteinEquation_schwarzschildProfile`: they solve the vacuum equation

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §100
-/

@[expose] public section

open scoped ContDiff
open PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.BlackHoles

private theorem pos_of_mem {rs r : ℝ} (hr : r ∈ Set.Ioi (max rs 0)) : 0 < 1 - rs / r := by
  have h0 : 0 < r := lt_of_le_of_lt (le_max_right _ _) hr
  rw [sub_pos, div_lt_one h0]
  exact lt_of_le_of_lt (le_max_left _ _) hr

theorem contDiffOn_log_one_sub_div (rs : ℝ) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => Real.log (1 - rs / p.2))
      (Set.univ ×ˢ Set.Ioi (max rs 0)) := by
  refine ContDiffOn.log (contDiffOn_const.sub (contDiffOn_const.div contDiffOn_snd
    fun p hp => ?_)) fun p hp => (pos_of_mem hp.2).ne'
  exact (lt_of_le_of_lt (le_max_right _ _) hp.2).ne'

/-- `ν = log(1 - r_s/r)` and `λ = -ν`, for all times and `r > max(r_s, 0)`. -/
noncomputable def schwarzschildProfile (rs : ℝ) : SphericalProfile where
  times := Set.univ
  radii := Set.Ioi (max rs 0)
  isOpen_times := isOpen_univ
  isOpen_radii := isOpen_Ioi
  radii_pos _ hr := lt_of_le_of_lt (le_max_right _ _) hr
  nu _ r := Real.log (1 - rs / r)
  lam _ r := -Real.log (1 - rs / r)
  smooth_nu := contDiffOn_log_one_sub_div rs
  smooth_lam := (contDiffOn_log_one_sub_div rs).neg

/-- The Schwarzschild profile solves the vacuum equation, for every real `r_s`. -/
theorem satisfiesEinsteinEquation_schwarzschildProfile (rs κ : ℝ) :
    SatisfiesEinsteinEquation (sphericalMetric (schwarzschildProfile rs)) 0 κ (fun _ => 0) := by
  refine (vacuum_iff (schwarzschildProfile rs) isPreconnected_univ isPreconnected_Ioi κ).2
    ⟨rs, fun _ => 0, fun t _ r hr => ?_⟩
  simp only [schwarzschildProfile, neg_neg, add_zero, and_true]
  exact Real.exp_log (pos_of_mem hr)

end PhysicsMath.Relativity.BlackHoles
