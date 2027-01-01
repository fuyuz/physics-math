module

public import PhysicsMath.Mathematics.ConvexGauge
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.TwoPointBound

/-!
# A diffusion on a circle from the curve of its mode

The amplitude `u = q/P` of an oscillating mode of a diffusion on a circle, relative to the
stationary density, is a closed curve around the origin. Here the curve is given and the diffusion
is constructed: let `u(θ) = e^{iθ}/g(θ)` be a strictly convex curve, `g + g'' > 0`, and let `ε > 0`
be a number with `g + ε g' > 0`. Then there is a diffusion on the circle of the angles `θ` with the
mode `u P` and the exponent `-(1 + iε)`. So every closed curve of class `C²` and positive curvature
around the origin occurs, and the ratio `ε` of the frequency and the decay rate can be any small
positive number (`IsConvexGauge.exists_forall_add_pos`).

With `μ = (g + g'')/(g + ε g')`, `K = ε μ - 2 g'/g` and the positive periodic solution `v` of
`v' = 1 - K v` the diffusion coefficient is `T = 1/μ`, the drift `f = T (2/v - K)`, the stationary
density `P = v μ/Z` and the current `J = 1/Z`, where `Z = ∫ v μ`. The affinity is `ε ∫ μ`.

## Physical assumptions
Those of `Basic.lean`; drift and diffusion coefficient are constructed.

Not covered: whether the mode is the slowest one of its diffusion.

## Main results
- `exists_diffusion_of_isGaugeSolution`: the diffusion, its current and its affinity
- `exists_diffusion_of_curve`: **every strictly convex curve around the origin is the amplitude of
  a mode of a diffusion**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Complex Function

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {g v : ℝ → ℝ} {ε : ℝ}

/-- The landscape with the diffusion coefficient `1/μ` and the drift `(2/v - K)/μ`. -/
private theorem isRatchetLandscape_of_gauge (hg : IsConvexGauge g)
    (hε : ∀ x, 0 < g x + ε * deriv g x) (hv : IsGaugeSolution g ε (2 * Real.pi) v) :
    IsRatchetLandscape (fun x => (2 / v x - gaugeRate g ε x) / gaugeWeight g ε x)
      (fun x => (gaugeWeight g ε x)⁻¹) (2 * Real.pi) where
  period_pos := Real.two_pi_pos
  continuous_force := ((continuous_const.div hv.continuous fun x => (hv.pos x).ne').sub
    (hg.continuous_gaugeRate hε)).div (hg.continuous_gaugeWeight hε) fun x =>
      (hg.gaugeWeight_pos hε x).ne'
  continuous_temperature := (hg.continuous_gaugeWeight hε).inv₀ fun x =>
    (hg.gaugeWeight_pos hε x).ne'
  periodic_force x := by
    simp only [hv.periodic x, periodic_gaugeRate hg.periodic ε x,
      periodic_gaugeWeight hg.periodic ε x]
  periodic_temperature x := by simp only [periodic_gaugeWeight hg.periodic ε x]
  temperature_pos x := inv_pos.2 (hg.gaugeWeight_pos hε x)

/-- Its stationary density is `v μ/Z`, with the current `1/Z`. -/
private theorem isStationaryRatchet_of_gauge (hg : IsConvexGauge g)
    (hε : ∀ x, 0 < g x + ε * deriv g x) (hv : IsGaugeSolution g ε (2 * Real.pi) v) (Z : ℝ) :
    IsStationaryRatchet (fun x => (2 / v x - gaugeRate g ε x) / gaugeWeight g ε x)
      (fun x => (gaugeWeight g ε x)⁻¹) (2 * Real.pi)
      (fun x => v x * gaugeWeight g ε x / Z) Z⁻¹ where
  periodic x := by simp only [hv.periodic x, periodic_gaugeWeight hg.periodic ε x]
  current x := by
    refine (((hv.hasDerivAt x).div_const Z).congr_of_eventuallyEq
      (.of_forall fun y => ?_)).congr_deriv ?_
    · have := (hg.gaugeWeight_pos hε y).ne'
      field_simp
    · have := (hg.gaugeWeight_pos hε x).ne'
      have := (hv.pos x).ne'
      field_simp
      ring

/-- The mode with the amplitude `u` and the exponent `-(1 + iε)`. -/
private theorem isDiffusionMode_of_gauge (hg : IsConvexGauge g)
    (hε : ∀ x, 0 < g x + ε * deriv g x) (hv : IsGaugeSolution g ε (2 * Real.pi) v) {Z : ℝ}
    (hZ : 0 < Z) :
    IsDiffusionMode (fun x => (2 / v x - gaugeRate g ε x) / gaugeWeight g ε x)
      (fun x => (gaugeWeight g ε x)⁻¹) (2 * Real.pi) (-(1 + ε * I))
      (fun x => gaugeCurve g x * (v x * gaugeWeight g ε x / Z : ℝ))
      fun x => gaugeCurve g x * (1 - (I - (deriv g x / g x : ℝ)) * v x) / Z where
  ne_zero h := mul_ne_zero (hg.gaugeCurve_ne_zero 0) (ofReal_ne_zero.2
    (div_pos (mul_pos (hv.pos 0) (hg.gaugeWeight_pos hε 0)) hZ).ne') (congrFun h 0)
  periodic x := by
    simp only [hg.periodic_gaugeCurve x, hv.periodic x, periodic_gaugeWeight hg.periodic ε x]
  current x := by
    have hZ' : (Z : ℂ) ≠ 0 := ofReal_ne_zero.2 hZ.ne'
    have hm : ∀ x, (gaugeWeight g ε x : ℂ) ≠ 0 := fun x =>
      ofReal_ne_zero.2 (hg.gaugeWeight_pos hε x).ne'
    refine (((hg.hasDerivAt_gaugeCurve x).mul
      ((hv.hasDerivAt x).div_const Z).ofReal_comp).congr_of_eventuallyEq
        (.of_forall fun y => ?_)).congr_deriv ?_
    · have := hm y
      simp only [Pi.mul_apply]
      push_cast
      field_simp
    · have := hm x
      have : (v x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hv.pos x).ne'
      push_cast
      field_simp
      ring
  continuity x := by
    have hg0 := (hg.pos x).ne'
    have h1 : 1 + deriv (deriv g) x / g x
        = gaugeWeight g ε x * (1 + ε * (deriv g x / g x)) := by
      have := (hε x).ne'
      rw [gaugeWeight]
      field_simp
    have h2 := congrArg ((↑) : ℝ → ℂ) h1
    have h3 := (((hg.hasDerivAt_deriv x).div (hg.hasDerivAt x) hg0).congr_deriv
      (g' := deriv (deriv g) x / g x - (deriv g x / g x) ^ 2) (by field_simp)).ofReal_comp
    refine (((hg.hasDerivAt_gaugeCurve x).mul ((((h3.const_sub I).mul
      (hv.hasDerivAt x).ofReal_comp)).const_sub 1)).div_const (Z : ℂ)).congr_deriv ?_
    simp only [gaugeRate, Pi.mul_apply, Pi.div_apply]
    push_cast at h2 ⊢
    linear_combination (gaugeCurve g x * v x / Z) * h2 - (gaugeCurve g x * v x / Z) * I_sq

/-- **The diffusion that belongs to a strictly convex curve** `u(θ) = e^{iθ}/g(θ)`, a number `ε`
and a periodic solution `v` of `v' = 1 - K v`: it has the mode `u P` with the exponent
`-(1 + iε)`, the affinity `ε ∫ μ` and the current `1/∫ v μ`. -/
theorem exists_diffusion_of_isGaugeSolution (hg : IsConvexGauge g)
    (hε : ∀ x, 0 < g x + ε * deriv g x) (hv : IsGaugeSolution g ε (2 * Real.pi) v) :
    ∃ (f T P : ℝ → ℝ) (J : ℝ) (c : ℝ → ℂ), IsRatchetLandscape f T (2 * Real.pi)
      ∧ IsStationaryRatchet f T (2 * Real.pi) P J ∧ ∫ x in 0..2 * Real.pi, P x = 1
      ∧ IsDiffusionMode f T (2 * Real.pi) (-(1 + ε * I)) (fun x => gaugeCurve g x * P x) c
      ∧ affinity f T (2 * Real.pi) = ε * ∫ x in 0..2 * Real.pi, gaugeWeight g ε x
      ∧ J = (∫ x in 0..2 * Real.pi, v x * gaugeWeight g ε x)⁻¹ := by
  have hvc := hv.continuous
  have hm := hg.continuous_gaugeWeight hε
  set Z := ∫ x in 0..2 * Real.pi, v x * gaugeWeight g ε x with hZdef
  have hZ : 0 < Z := intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (fun x => mul_pos (hv.pos x) (hg.gaugeWeight_pos hε x)) Real.two_pi_pos
  refine ⟨_, _, _, _, _, isRatchetLandscape_of_gauge hg hε hv,
    isStationaryRatchet_of_gauge hg hε hv Z, ?_, isDiffusionMode_of_gauge hg hε hv hZ, ?_, rfl⟩
  · rw [intervalIntegral.integral_div, ← hZdef, div_self hZ.ne']
  · have h1 : ∀ x, (2 / v x - gaugeRate g ε x) / gaugeWeight g ε x / (gaugeWeight g ε x)⁻¹
        = 2 * (v x)⁻¹ - gaugeRate g ε x := fun x => by
      have := (hg.gaugeWeight_pos hε x).ne'
      field_simp
    have h2 := hg.continuous_gaugeRate hε
    have h3 : Continuous fun x => (v x)⁻¹ := hvc.inv₀ fun x => (hv.pos x).ne'
    simp only [affinity, h1]
    rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (h2.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      hv.integral_inv hg hε hg.periodic, hg.integral_gaugeRate hε hg.periodic]
    ring

/-- **Every strictly convex curve around the origin is the amplitude of a mode**: for a curve
`u(θ) = e^{iθ}/g(θ)` with `g + g'' > 0` and a number `ε > 0` with `g + ε g' > 0` there is a
diffusion on a circle with the stationary density `P`, a positive current, and the mode `u P` with
the exponent `-(1 + iε)`. -/
theorem exists_diffusion_of_curve (hg : IsConvexGauge g) (hε0 : 0 < ε)
    (hε : ∀ x, 0 < g x + ε * deriv g x) :
    ∃ (f T P : ℝ → ℝ) (J : ℝ) (c : ℝ → ℂ), IsRatchetLandscape f T (2 * Real.pi)
      ∧ IsStationaryRatchet f T (2 * Real.pi) P J ∧ ∫ x in 0..2 * Real.pi, P x = 1 ∧ 0 < J
      ∧ IsDiffusionMode f T (2 * Real.pi) (-(1 + ε * I)) (fun x => gaugeCurve g x * P x) c := by
  obtain ⟨v, hv⟩ := hg.exists_isGaugeSolution hε hε0 Real.two_pi_pos hg.periodic
  obtain ⟨f, T, P, J, c, h1, h2, h3, h4, h5, -⟩ := exists_diffusion_of_isGaugeSolution hg hε hv
  refine ⟨f, T, P, J, c, h1, h2, h3, (h2.current_pos_iff h1 h3).2 ?_, h4⟩
  rw [← affinity, h5]
  exact mul_pos hε0 (hg.integral_gaugeWeight_pos hε Real.two_pi_pos)

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
