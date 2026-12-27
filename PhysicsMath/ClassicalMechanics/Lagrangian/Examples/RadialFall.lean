module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhysicsMath.ClassicalMechanics.Lagrangian.NaturalLagrangian
public import PhysicsMath.ClassicalMechanics.Lagrangian.StationaryAction
public import PhysicsMath.ClassicalMechanics.Lagrangian.Symmetry.Energy

/-!
# Radial motion in an attractive `1/x` potential

A particle on the half-line `x > 0` in the potential `V = -k/x` with `k > 0`, so that
`m x'' = -k/x²`. Such a motion begins or ends at the centre, so it cannot be described for all
times: the principle of stationary action for all times, `IsStationary`, has no solution at all.
The principle on an open set of times has one, `x(t) = (9k/(2m))^(1/3) t^(2/3)` for `t > 0`, the
motion out of the centre with zero total energy.

## Physical assumptions
- The principle of stationary action, `IsStationaryOn` (from `Lagrangian/Postulates.lean`).

The system itself is an input: `L = m v²/2 + k/x` on the half-line.

## Main results
- `isStationaryOn_radialFallPath`: `x(t) = (9k/(2m))^(1/3) t^(2/3)` is stationary on `(0, ∞)`
- `energyFunction_radialFallPath`: its total energy is zero
- `not_isStationary_radialFall`: no motion in this potential, with zero energy or any other, exists
  for all times

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §11
-/

@[expose] public section

open Set
open scoped Gradient

namespace PhysicsMath.ClassicalMechanics.Lagrangian

open Newtonian

/-- A particle of mass `m` on the half-line `x > 0` in the potential `-k/x`. -/
noncomputable def radialFall (m k : ℝ) (hm : 0 < m) : ConservativeSystem ℝ where
  mass := m
  mass_pos := hm
  potential := fun x => -k / x
  domain := Ioi 0
  isOpen_domain := isOpen_Ioi
  differentiableOn_potential := fun _ hx =>
    ((differentiableAt_const _).div differentiableAt_id (ne_of_gt hx)).differentiableWithinAt

variable {m k : ℝ} {hm : 0 < m}

/-- The potential `-k/x` is twice continuously differentiable on the half-line. -/
theorem contDiffOn_potential_radialFall :
    ContDiffOn ℝ 2 (radialFall m k hm).potential (radialFall m k hm).domain :=
  fun _ hx => (contDiffAt_const.div contDiffAt_id (ne_of_gt hx)).contDiffWithinAt

/-- The Lagrangian `m v²/2 + k/x` of radial motion. -/
noncomputable def radialFallLagrangian (m k : ℝ) (hm : 0 < m) : Lagrangian ℝ :=
  natural (radialFall m k hm) contDiffOn_potential_radialFall

/-- The force is the inverse-square attraction `-k/x²`. -/
theorem force_radialFall {x : ℝ} (hx : 0 < x) : (radialFall m k hm).force x = -(k / x ^ 2) := by
  have h : HasDerivAt (fun y : ℝ => -k / y) (k / x ^ 2) x := by
    refine ((hasDerivAt_const x (-k)).div (hasDerivAt_id x) hx.ne').congr_deriv ?_
    simp
  change -∇ (fun y : ℝ => -k / y) x = _
  rw [gradient_eq_deriv', h.deriv]

/-- The energy function is `m v²/2 - k/x`. -/
theorem energyFunction_radialFall (t x v : ℝ) :
    (radialFallLagrangian m k hm).energyFunction t x v = m / 2 * v ^ 2 - k / x := by
  rw [energyFunction, radialFallLagrangian, momentum_natural]
  simp only [natural, radialFall, _root_.smul_apply, innerSL_apply_apply, Real.inner_apply,
    smul_eq_mul, Real.norm_eq_abs, sq_abs]
  ring

/-- The path `x(t) = (9k/(2m))^(1/3) t^(2/3)`. Only its values for `t > 0` have a meaning. -/
noncomputable def radialFallPath (m k t : ℝ) : ℝ :=
  (9 * k / (2 * m)) ^ ((1 : ℝ) / 3) * t ^ ((2 : ℝ) / 3)

/-- The constant `C = (9k/(2m))^(1/3)` of the path satisfies `2 m C³ = 9 k`. -/
private theorem radialFall_const (hm : 0 < m) (hk : 0 < k) :
    0 < (9 * k / (2 * m)) ^ ((1 : ℝ) / 3)
      ∧ 2 * m * ((9 * k / (2 * m)) ^ ((1 : ℝ) / 3)) ^ 3 = 9 * k := by
  have h : 0 < 9 * k / (2 * m) := by positivity
  refine ⟨Real.rpow_pos_of_pos h _, ?_⟩
  rw [show (1 : ℝ) / 3 = ((3 : ℕ) : ℝ)⁻¹ by norm_num,
    Real.rpow_inv_natCast_pow h.le three_ne_zero]
  field_simp

/-- The velocity and the acceleration of the path, written with `u = t^(1/3)`. -/
private theorem radialFallPath_derivs {t : ℝ} (ht : 0 < t) :
    radialFallPath m k t = (9 * k / (2 * m)) ^ ((1 : ℝ) / 3) * (t ^ ((1 : ℝ) / 3)) ^ 2
    ∧ deriv (radialFallPath m k) t
        = (9 * k / (2 * m)) ^ ((1 : ℝ) / 3) * (2 / 3) * (t ^ ((1 : ℝ) / 3))⁻¹
    ∧ deriv (deriv (radialFallPath m k)) t
        = -((9 * k / (2 * m)) ^ ((1 : ℝ) / 3) * (2 / 9) * ((t ^ ((1 : ℝ) / 3)) ^ 4)⁻¹) := by
  set C := (9 * k / (2 * m)) ^ ((1 : ℝ) / 3) with hC
  have hpos : ∀ r : ℝ, 0 < r →
      HasDerivAt (radialFallPath m k) (C * (2 / 3 * r ^ ((2 : ℝ) / 3 - 1))) r := fun r hr =>
    (Real.hasDerivAt_rpow_const (Or.inl hr.ne')).const_mul C
  have hvel : deriv (radialFallPath m k) =ᶠ[nhds t] fun r => C * (2 / 3 * r ^ ((2 : ℝ) / 3 - 1)) :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun r hr => (hpos r hr).deriv
  have hacc : HasDerivAt (fun r => C * (2 / 3 * r ^ ((2 : ℝ) / 3 - 1)))
      (C * (2 / 3 * (((2 : ℝ) / 3 - 1) * t ^ ((2 : ℝ) / 3 - 1 - 1)))) t :=
    ((Real.hasDerivAt_rpow_const (Or.inl ht.ne')).const_mul (2 / 3)).const_mul C
  have h2 : t ^ ((2 : ℝ) / 3) = (t ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_mul_natCast ht.le]
    norm_num
  have h1 : t ^ ((2 : ℝ) / 3 - 1) = (t ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [← Real.rpow_neg ht.le]
    norm_num
  have h4 : t ^ ((2 : ℝ) / 3 - 1 - 1) = ((t ^ ((1 : ℝ) / 3)) ^ 4)⁻¹ := by
    rw [← Real.rpow_mul_natCast ht.le, ← Real.rpow_neg ht.le]
    norm_num
  refine ⟨by rw [radialFallPath, h2, hC], ?_, ?_⟩
  · rw [(hpos t ht).deriv, h1]
    ring
  · rw [hvel.deriv_eq, hacc.deriv, h4]
    ring

/-- **The fall in a `1/x` potential** `x(t) = (9k/(2m))^(1/3) t^(2/3)` satisfies the principle of
stationary action for all positive times. -/
theorem isStationaryOn_radialFallPath (hk : 0 < k) :
    IsStationaryOn (radialFallLagrangian m k hm) (Ioi 0) (radialFallPath m k) := by
  refine SolvesEulerLagrangeOn.isStationaryOn
    ((solvesEulerLagrangeOn_natural_iff _ _ isOpen_Ioi _).2 ⟨?_, ?_, ?_⟩)
  · exact contDiffOn_const.mul
      (contDiffOn_id.rpow_const_of_ne fun t ht => ne_of_gt ht)
  · intro t ht
    exact mul_pos (radialFall_const hm hk).1 (Real.rpow_pos_of_pos ht _)
  · intro t ht
    obtain ⟨hC, hC3⟩ := radialFall_const hm hk
    obtain ⟨hx, -, ha⟩ := radialFallPath_derivs (m := m) (k := k) ht
    have hu : 0 < t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
    rw [force_radialFall (show 0 < radialFallPath m k t by rw [hx]; positivity), ha, hx]
    set C := (9 * k / (2 * m)) ^ ((1 : ℝ) / 3)
    set u := t ^ ((1 : ℝ) / 3)
    change m • _ = _
    rw [smul_eq_mul]
    field_simp
    linear_combination -hC3

/-- The total energy of `radialFallPath` is zero. -/
theorem energyFunction_radialFallPath (hk : 0 < k) {t : ℝ} (ht : 0 < t) :
    (radialFallLagrangian m k hm).energyFunction t (radialFallPath m k t)
      (deriv (radialFallPath m k) t) = 0 := by
  obtain ⟨hC, hC3⟩ := radialFall_const hm hk
  obtain ⟨hx, hv, -⟩ := radialFallPath_derivs (m := m) (k := k) ht
  have hu : 0 < t ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ht _
  rw [energyFunction_radialFall, hv, hx]
  set C := (9 * k / (2 * m)) ^ ((1 : ℝ) / 3)
  set u := t ^ ((1 : ℝ) / 3)
  field_simp
  linear_combination hC3

/-- **No motion in an attractive `1/x` potential exists for all times**: the principle of
stationary action for all times has no solution. In particular there is none of zero total energy.

The acceleration is negative everywhere, and a concave function that is not constant takes negative
values. -/
theorem not_isStationary_radialFall (hk : 0 < k) (x : ℝ → ℝ) :
    ¬ IsStationary (radialFallLagrangian m k hm) x := by
  intro h
  obtain ⟨hx, hpos, heq⟩ :=
    (solvesEulerLagrange_natural_iff _ _ x).1 h.solvesEulerLagrange
  replace hpos : ∀ t, 0 < x t := hpos
  have hacc : ∀ t, deriv (deriv x) t < 0 := fun t => by
    have h := heq t
    rw [force_radialFall (hpos t)] at h
    change m • deriv (deriv x) t = _ at h
    rw [smul_eq_mul] at h
    have : 0 < k / x t ^ 2 := div_pos hk (pow_pos (hpos t) 2)
    exact neg_of_mul_neg_right (by rw [h]; linarith) hm.le
  have hv : StrictAnti (deriv x) := strictAnti_of_deriv_neg hacc
  have hd : Differentiable ℝ x := hx.differentiable two_ne_zero
  -- the velocity is not zero at both `t = 0` and `t = 1`
  obtain ⟨t₀, h₀⟩ : ∃ t₀, deriv x t₀ ≠ 0 := by
    by_cases h0 : deriv x 0 = 0
    · exact ⟨1, (h0 ▸ hv zero_lt_one).ne⟩
    · exact ⟨0, h0⟩
  -- the tangent at `t₀` reaches zero at `t₁`, and the path lies below the tangent
  set t₁ := t₀ - x t₀ / deriv x t₀ with ht₁
  have htangent : deriv x t₀ * (t₁ - t₀) = -x t₀ := by
    rw [ht₁]
    field_simp
    ring
  have hbelow : x t₁ ≤ x t₀ + deriv x t₀ * (t₁ - t₀) := by
    rcases lt_or_gt_of_ne h₀ with hneg | hpos'
    · have hlt : t₀ < t₁ := by
        have := div_neg_of_pos_of_neg (hpos t₀) hneg
        linarith
      obtain ⟨c, hc, hslope⟩ :=
        exists_deriv_eq_slope x hlt hd.continuous.continuousOn hd.differentiableOn
      have h' : x t₁ - x t₀ = deriv x c * (t₁ - t₀) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
      have := mul_le_mul_of_nonneg_right (hv hc.1).le (sub_nonneg.2 hlt.le)
      linarith
    · have hlt : t₁ < t₀ := by
        have := div_pos (hpos t₀) hpos'
        linarith
      obtain ⟨c, hc, hslope⟩ :=
        exists_deriv_eq_slope x hlt hd.continuous.continuousOn hd.differentiableOn
      have h' : x t₀ - x t₁ = deriv x c * (t₀ - t₁) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hlt.ne')]
      have := mul_le_mul_of_nonneg_right (hv hc.2).le (sub_nonneg.2 hlt.le)
      linarith
  have := hpos t₁
  linarith

end PhysicsMath.ClassicalMechanics.Lagrangian
