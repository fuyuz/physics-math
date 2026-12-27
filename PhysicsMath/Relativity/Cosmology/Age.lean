module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhysicsMath.Relativity.Cosmology.Friedmann

/-!
# The beginning of an expanding universe

If `a > 0`, `a'' ≤ 0` and `a'(t₀) > 0`, then the model does not reach further into the past than
`a(t₀)/a'(t₀)` (in `x⁰ = c · time`, so the bound on the time is `a(t₀)/(c a'(t₀))`, the Hubble
time). By the acceleration equation `a'' ≤ 0` holds if `ε + 3 p ≥ 0`, `Λ ≤ 0` and `κ ≥ 0`.

This is a statement about these symmetric models only: there is no scale factor that satisfies the
hypotheses on a longer interval. It is not one of the singularity theorems of Penrose and Hawking,
which need no symmetry and conclude that some geodesic is incomplete. Nothing is claimed here about
curvature or density becoming infinite.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Main results
- `sub_lt_hubbleLength`: the bound for a concave scale factor
- `FriedmannEquations.sub_lt_hubbleLength`, `sub_lt_hubbleLength_of_satisfiesEinsteinEquation`

## References
- R. M. Wald, *General Relativity*, §5.2
-/

@[expose] public section

open Set PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k Λ κ t₀ t₁ : ℝ} {ε p : ℝ → ℝ}

/-- **A bound on the age of a decelerating universe**: if `a'` does not increase on `[t₁, t₀]` and
`a'(t₀) > 0`, then `t₀ - t₁ < a(t₀)/a'(t₀)`. -/
theorem sub_lt_hubbleLength (h : t₁ ≤ t₀) (hsub : Icc t₁ t₀ ⊆ a.times)
    (hanti : AntitoneOn (deriv a.toFun) (Icc t₁ t₀)) (ha' : 0 < deriv a.toFun t₀) :
    t₀ - t₁ < a.toFun t₀ / deriv a.toFun t₀ := by
  have h₀ : t₀ ∈ Icc t₁ t₀ := right_mem_Icc.2 h
  rw [lt_div_iff₀ ha']
  rcases h.eq_or_lt with rfl | hlt
  · rw [sub_self, zero_mul]
    exact a.pos _ (hsub h₀)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope a.toFun (deriv a.toFun) hlt
    (a.smooth.continuousOn.mono hsub)
    (fun x hx => a.hasDerivAt (hsub (Ioo_subset_Icc_self hx)))
  have hle := hanti (Ioo_subset_Icc_self hc) h₀ hc.2.le
  rw [hslope, le_div_iff₀ (sub_pos.2 hlt)] at hle
  linarith [a.pos t₁ (hsub (left_mem_Icc.2 h))]

/-- The bound on the age for a solution of the Friedmann equations with `ε + 3 p ≥ 0` and
`Λ ≤ 0`. -/
theorem FriedmannEquations.sub_lt_hubbleLength (h : t₁ ≤ t₀) (hsub : Icc t₁ t₀ ⊆ a.times)
    (hF : ∀ t ∈ Icc t₁ t₀, FriedmannEquations a k Λ κ ε p t) (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0)
    (hmatter : ∀ t ∈ Icc t₁ t₀, 0 ≤ ε t + 3 * p t) (ha' : 0 < deriv a.toFun t₀) :
    t₀ - t₁ < a.toFun t₀ / deriv a.toFun t₀ := by
  refine Cosmology.sub_lt_hubbleLength h hsub ?_ ha'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := deriv (deriv a.toFun)) (convex_Icc t₁ t₀)
    (a.contDiffOn_deriv.continuousOn.mono hsub)
    (fun t ht => (a.hasDerivAt_deriv (hsub (interior_subset ht))).hasDerivWithinAt) fun t ht => ?_
  have ht' := interior_subset ht
  have hpos := a.pos t (hsub ht')
  have hacc := (hF t ht').acceleration
  rw [div_eq_iff hpos.ne'] at hacc
  rw [hacc]
  refine mul_nonpos_of_nonpos_of_nonneg ?_ hpos.le
  have := mul_nonneg hκ (hmatter t ht')
  linarith

/-- **A bound on the age of the universe from Einstein's equation**: for a comoving perfect fluid
with `ε + 3 p ≥ 0`, with `Λ ≤ 0` and `κ ≥ 0`, a model that expands at `t₀` reaches less than
`a(t₀)/a'(t₀)` into the past. -/
theorem sub_lt_hubbleLength_of_satisfiesEinsteinEquation
    (hE : SatisfiesEinsteinEquation (flrwMetric a k) Λ κ (comovingFluid a k ε p))
    (hκ : 0 ≤ κ) (hΛ : Λ ≤ 0) (h : t₁ ≤ t₀) (hsub : Icc t₁ t₀ ⊆ a.times)
    (hmatter : ∀ t ∈ Icc t₁ t₀, 0 ≤ ε t + 3 * p t) (ha' : 0 < deriv a.toFun t₀) :
    t₀ - t₁ < a.toFun t₀ / deriv a.toFun t₀ :=
  FriedmannEquations.sub_lt_hubbleLength h hsub
    (fun t ht => satisfiesEinsteinEquation_flrwMetric_iff.1 hE t (hsub ht)) hκ hΛ hmatter ha'

end PhysicsMath.Relativity.Cosmology
