module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import PhysicsMath.Mathematics.RiccatiComparison
public import PhysicsMath.Relativity.Cosmology.Examples.Flat
public import PhysicsMath.Relativity.Cosmology.HubbleRate

/-!
# The cosmic no-hair theorem in the isotropic case

With `Λ > 0`, spatial curvature `k ≤ 0`, matter with `ε ≥ 0` and `ε + 3 p ≥ 0` and expansion at one
time, the Hubble rate satisfies `Λ/3 ≤ H²` and
`H² - Λ/3 ≤ (Λ/3)/sinh² (√(Λ/3) (x⁰ - t₀))` for `x⁰ > t₀`: the expansion approaches that of de
Sitter space exponentially fast. This is Wald's theorem, restricted to homogeneous and isotropic
universes. The exact solution for dust with `Λ` is `a = sinh^(2/3) (√(3Λ) x⁰/2)`.

The statement is about an interval of times of the model. It does not say that the model exists for
all later times.

## Physical assumptions
- Einstein's equation, `SatisfiesEinsteinEquation`, which follows from stationary action
  (`General/Action/StationaryAction.lean`).

## Inputs
The symmetric form of the metric and a comoving perfect fluid with `ε ≥ 0` and `ε + 3 p ≥ 0`.

## Main results
- `FriedmannEquations.cosmologicalConstant_le`: `Λ/3 ≤ H²`
- `hubbleRate_sq_sub_le`, `hubbleRate_sq_sub_le_of_satisfiesEinsteinEquation`
- `satisfiesEinsteinEquation_dustLambda`

## Not covered
Anisotropic universes (Wald's theorem covers the Bianchi models) and inhomogeneities.

## References
- R. M. Wald, *Asymptotic behavior of homogeneous cosmological models in the presence of a positive
  cosmological constant*, Phys. Rev. D 28, 2118 (1983)
-/

@[expose] public section

open Set Real PhysicsMath.Mathematics PhysicsMath.Relativity.General

namespace PhysicsMath.Relativity.Cosmology

variable {a : ScaleFactor} {k Λ κ t t₀ t₁ : ℝ} {ε p : ℝ → ℝ} {s : Set ℝ}

/-- `Λ/3 ≤ H²` for `k ≤ 0` and `ε ≥ 0`. -/
theorem FriedmannEquations.cosmologicalConstant_le (h : FriedmannEquations a k Λ κ ε p t)
    (hk : k ≤ 0) (hκ : 0 ≤ κ) (hε : 0 ≤ ε t) : Λ / 3 ≤ hubbleRate a t ^ 2 := by
  have h1 := h.first_hubbleRate
  have h2 : 3 * k / a.toFun t ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith [mul_nonneg hκ hε]

/-- **The cosmic no-hair theorem**, isotropic case: on an interval `s` of times with `Λ > 0`,
`k ≤ 0`, `ε ≥ 0`, `ε + 3 p ≥ 0` and expansion at one time `t₁`,
`H² - Λ/3 ≤ (Λ/3)/sinh² (√(Λ/3) (t - t₀))` for `t₀ < t` in `s`. -/
theorem hubbleRate_sq_sub_le (hs : IsPreconnected s) (hsa : s ⊆ a.times)
    (hF : ∀ t ∈ s, FriedmannEquations a k Λ κ ε p t) (hΛ : 0 < Λ) (hk : k ≤ 0) (hκ : 0 ≤ κ)
    (hε : ∀ t ∈ s, 0 ≤ ε t) (hmatter : ∀ t ∈ s, 0 ≤ ε t + 3 * p t) (h₁ : t₁ ∈ s)
    (hexp : 0 < deriv a.toFun t₁) (h₀ : t₀ ∈ s) (ht : t ∈ s) (hlt : t₀ < t) :
    hubbleRate a t ^ 2 - Λ / 3 ≤ Λ / 3 / sinh (√(Λ / 3) * (t - t₀)) ^ 2 := by
  set h := √(Λ / 3) with hh
  have hh0 : 0 < h := sqrt_pos.2 (by positivity)
  have hh2 : h ^ 2 = Λ / 3 := sq_sqrt (by positivity)
  have hH : ∀ t ∈ s, h ^ 2 ≤ hubbleRate a t ^ 2 := fun t ht => by
    rw [hh2]
    exact (hF t ht).cosmologicalConstant_le hk hκ (hε t ht)
  have hcont : ContinuousOn (hubbleRate a) s := fun t ht =>
    (hasDerivAt_hubbleRate a (hsa ht)).continuousAt.continuousWithinAt
  -- the universe expands at all times of `s`
  have hH1 : 0 < hubbleRate a t₁ := div_pos hexp (a.pos t₁ (hsa h₁))
  have hpos : ∀ t ∈ s, h ≤ hubbleRate a t := fun t ht => by
    have h0 : 0 < hubbleRate a t := by
      by_contra hneg
      obtain ⟨c, hc, hc0⟩ := hs.intermediate_value ht h₁ hcont ⟨not_lt.1 hneg, hH1.le⟩
      have := hH c hc
      rw [hc0] at this
      nlinarith
    nlinarith [hH t ht]
  have hsub : Icc t₀ t ⊆ s := hs.Icc_subset h₀ ht
  rw [← hh2]
  refine sq_sub_sq_le_div_sinh_sq hh0 hlt
    (fun x hx => hasDerivAt_hubbleRate a (hsa (hsub hx))) (fun x hx => ?_)
    (fun x hx => hpos x (hsub hx))
  have h2 := (hF x (hsub hx)).acceleration
  have h3 := mul_nonneg hκ (hmatter x (hsub hx))
  linarith

/-- **The cosmic no-hair theorem from Einstein's equation**. -/
theorem hubbleRate_sq_sub_le_of_satisfiesEinsteinEquation
    (hE : SatisfiesEinsteinEquation (flrwMetric a k) Λ κ (comovingFluid a k ε p))
    (hs : IsPreconnected s) (hsa : s ⊆ a.times) (hΛ : 0 < Λ) (hk : k ≤ 0) (hκ : 0 ≤ κ)
    (hε : ∀ t ∈ s, 0 ≤ ε t) (hmatter : ∀ t ∈ s, 0 ≤ ε t + 3 * p t) (h₁ : t₁ ∈ s)
    (hexp : 0 < deriv a.toFun t₁) (h₀ : t₀ ∈ s) (ht : t ∈ s) (hlt : t₀ < t) :
    hubbleRate a t ^ 2 - Λ / 3 ≤ Λ / 3 / sinh (√(Λ / 3) * (t - t₀)) ^ 2 :=
  hubbleRate_sq_sub_le hs hsa
    (fun t ht => satisfiesEinsteinEquation_flrwMetric_iff.1 hE t (hsa ht)) hΛ hk hκ hε hmatter h₁
    hexp h₀ ht hlt

/-! ### Dust with a cosmological constant -/

/-- The scale factor `a(x⁰) = sinh^(2/3) (√(3Λ) x⁰/2)` for `x⁰ > 0`, written with
`3 √(Λ/3)/2 = √(3Λ)/2`. -/
noncomputable def dustLambdaScaleFactor (Λ : ℝ) (hΛ : 0 < Λ) : ScaleFactor where
  times := Ioi 0
  isOpen_times := isOpen_Ioi
  toFun t := sinh (3 * √(Λ / 3) / 2 * t) ^ (2 / 3 : ℝ)
  smooth t ht := by
    have h : 0 < sinh (3 * √(Λ / 3) / 2 * t) :=
      sinh_pos_iff.2 (mul_pos (by positivity) ht)
    exact ((contDiffAt_rpow_const_of_ne h.ne').comp t
      (contDiff_sinh.comp (contDiff_const.mul contDiff_id)).contDiffAt).contDiffWithinAt
  pos t ht := rpow_pos_of_pos (sinh_pos_iff.2 (mul_pos (by positivity) ht)) _

/-- `H = √(Λ/3) coth (√(3Λ) x⁰/2)` for dust with `Λ`. -/
theorem hubbleRate_dustLambda (hΛ : 0 < Λ) (ht : 0 < t) :
    hubbleRate (dustLambdaScaleFactor Λ hΛ) t
      = √(Λ / 3) * (cosh (3 * √(Λ / 3) / 2 * t) / sinh (3 * √(Λ / 3) / 2 * t)) := by
  set c := 3 * √(Λ / 3) / 2 with hc
  have hs : 0 < sinh (c * t) := sinh_pos_iff.2 (mul_pos (by positivity) ht)
  have hd : HasDerivAt (fun t => sinh (c * t) ^ (2 / 3 : ℝ))
      (cosh (c * t) * c * (2 / 3) * sinh (c * t) ^ ((2 / 3 : ℝ) - 1)) t := by
    have h := (hasDerivAt_id t).const_mul c |>.sinh
    simp only [id_eq, mul_one] at h
    exact h.rpow_const (Or.inl hs.ne')
  change deriv (fun t => sinh (c * t) ^ (2 / 3 : ℝ)) t / sinh (c * t) ^ (2 / 3 : ℝ) = _
  have hp := (rpow_pos_of_pos hs (2 / 3 : ℝ)).ne'
  have e : √(Λ / 3) = 2 * c / 3 := by rw [hc]; ring
  rw [hd.deriv, rpow_sub_one hs.ne', e]
  field_simp

/-- **Dust with a cosmological constant**: `a = sinh^(2/3) (√(3Λ) x⁰/2)` and
`ε = Λ/(κ sinh² (√(3Λ) x⁰/2))` solve Einstein's equation with `k = 0` and `p = 0`. -/
theorem satisfiesEinsteinEquation_dustLambda (hΛ : 0 < Λ) (hκ : κ ≠ 0) :
    SatisfiesEinsteinEquation (flrwMetric (dustLambdaScaleFactor Λ hΛ) 0) Λ κ
      (comovingFluid (dustLambdaScaleFactor Λ hΛ) 0
        (fun t => Λ / (κ * sinh (3 * √(Λ / 3) / 2 * t) ^ 2)) fun _ => 0) := by
  refine satisfiesEinsteinEquation_flrwMetric_iff.2 fun t (ht : 0 < t) => ?_
  set A := dustLambdaScaleFactor Λ hΛ with hA
  set h := √(Λ / 3) with hh
  set c := 3 * h / 2 with hc
  have hh2 : h ^ 2 = Λ / 3 := sq_sqrt (by positivity)
  have hs : 0 < sinh (c * t) := sinh_pos_iff.2 (mul_pos (by positivity) ht)
  have hcs : cosh (c * t) ^ 2 = sinh (c * t) ^ 2 + 1 := cosh_sq _
  have hH : hubbleRate A t = h * (cosh (c * t) / sinh (c * t)) := hubbleRate_dustLambda hΛ ht
  -- the derivative of the Hubble rate, from the closed form
  have heq : hubbleRate A =ᶠ[nhds t] fun s => h * (cosh (c * s) / sinh (c * s)) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht) fun s hs => hubbleRate_dustLambda hΛ hs
  have hlin := (hasDerivAt_id t).const_mul c
  simp only [id_eq, mul_one] at hlin
  have hd := ((hlin.cosh.fun_div hlin.sinh hs.ne').const_mul h).congr_of_eventuallyEq heq
  have hu := (hasDerivAt_hubbleRate A (t := t) ht).unique hd
  have hsq : deriv A.toFun t ^ 2 / A.toFun t ^ 2 = hubbleRate A t ^ 2 := by
    rw [hubbleRate, div_pow]
  have ha := A.ne_zero (t := t) ht
  have hdd : deriv (deriv A.toFun) t / A.toFun t
      = h * ((sinh (c * t) * c * sinh (c * t) - cosh (c * t) * (cosh (c * t) * c))
          / sinh (c * t) ^ 2) + hubbleRate A t ^ 2 := by
    linear_combination hu
  have hΛh : Λ = 3 * h ^ 2 := by linarith
  have e1 : h * ((sinh (c * t) * c * sinh (c * t) - cosh (c * t) * (cosh (c * t) * c))
      / sinh (c * t) ^ 2) = -(h * c) / sinh (c * t) ^ 2 := by
    rw [show sinh (c * t) * c * sinh (c * t) - cosh (c * t) * (cosh (c * t) * c) = -c by
      linear_combination (-c) * hcs]
    ring
  have e2 : hubbleRate A t ^ 2 = h ^ 2 + h ^ 2 / sinh (c * t) ^ 2 := by
    have := hs.ne'
    rw [hH, mul_pow, div_pow, hcs]
    field_simp
  constructor
  · rw [add_zero, mul_div_assoc, hsq, e2, hΛh]
    have := hs.ne'
    field_simp
    ring
  · rw [add_zero, mul_div_assoc, hsq, hdd, e1, e2, hΛh, mul_zero, neg_zero, hc]
    ring

end PhysicsMath.Relativity.Cosmology
