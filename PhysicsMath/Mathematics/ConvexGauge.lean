module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Instances.Real.Lemmas
public import PhysicsMath.Mathematics.PeriodicDeriv
public import PhysicsMath.Mathematics.PeriodicLinearSource

/-!
# Convex curves around the origin and a periodic linear equation

A closed curve around the origin that is given by the angle is `u(θ) = e^{iθ}/g(θ)` with a positive
function `g` of period `2π`, the gauge of the curve. Its curvature has the sign of `g + g''`, and
for `g + g'' > 0` the curve is the boundary of a strictly convex body; `g` is then also the support
function of the polar body.

For a number `ε` with `g + ε g' > 0` let `μ = (g + g'')/(g + ε g')` and `K = ε μ - 2 g'/g`. The
positive periodic solution `v` of `v' = 1 - K v` exists for `ε > 0`. With it `u` solves a linear
equation of second order with periodic coefficients, which is used in
`StochasticThermodynamics/DiffusionOnCircle/FromCurve.lean`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsConvexGauge g`, `gaugeCurve g`: the gauge and its curve
- `gaugeWeight g ε`, `gaugeRate g ε`: the functions `μ` and `K`
- `IsGaugeSolution g ε ℓ v`: a positive solution of `v' = 1 - K v` with the period `ℓ`

## Main results
- `IsConvexGauge.im_conj_deriv_mul_deriv`: the sign of the curvature
- `IsConvexGauge.exists_forall_add_pos`: `g + ε g' > 0` for every small `ε`
- `IsConvexGauge.exists_isGaugeSolution`
- `IsConvexGauge.exp_periodicPhase_gaugeRate`: `e^{∫K}` without the second derivative of `g`
- `IsGaugeSolution.integral_inv`: `∫ 1/v = ε ∫ μ`
- `IsGaugeSolution.integral_mul_weight`: `ε ∫ v μ = ∫ (1 + 2 v g'/g)`
-/

@[expose] public section

open Function Real
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

variable {g v : ℝ → ℝ} {ε ℓ : ℝ}

/-- **The gauge of a strictly convex curve** `e^{iθ}/g(θ)` around the origin, twice continuously
differentiable and with `g + g'' > 0`. -/
structure IsConvexGauge (g : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 2 g
  periodic : Periodic g (2 * π)
  pos : ∀ x, 0 < g x
  curvature_pos : ∀ x, 0 < g x + deriv (deriv g) x

/-- **The curve with the gauge `g`**, `u(θ) = e^{iθ}/g(θ)`. -/
noncomputable def gaugeCurve (g : ℝ → ℝ) (x : ℝ) : ℂ := Complex.exp (x * Complex.I) / g x

/-- The function `μ = (g + g'')/(g + ε g')`. -/
noncomputable def gaugeWeight (g : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (g x + deriv (deriv g) x) / (g x + ε * deriv g x)

/-- The function `K = ε μ - 2 g'/g`. -/
noncomputable def gaugeRate (g : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  ε * gaugeWeight g ε x - 2 * (deriv g x / g x)

/-- **A positive periodic solution** of `v' = 1 - K v`, where `K` belongs to the gauge `g`. -/
structure IsGaugeSolution (g : ℝ → ℝ) (ε ℓ : ℝ) (v : ℝ → ℝ) : Prop where
  periodic : Periodic v ℓ
  pos : ∀ x, 0 < v x
  hasDerivAt : ∀ x, HasDerivAt v (1 - gaugeRate g ε x * v x) x

theorem periodic_gaugeWeight (hg : Periodic g ℓ) (ε : ℝ) : Periodic (gaugeWeight g ε) ℓ :=
  fun x => by
    simp only [gaugeWeight, hg x, periodic_deriv hg x, periodic_deriv (periodic_deriv hg) x]

theorem periodic_gaugeRate (hg : Periodic g ℓ) (ε : ℝ) : Periodic (gaugeRate g ε) ℓ := fun x => by
  simp only [gaugeRate, periodic_gaugeWeight hg ε x, hg x, periodic_deriv hg x]

/-- The function `(g² + g'²)/(g (g + ε g'))`, which is equal to `μ` plus a derivative. -/
noncomputable def gaugeDecay (g : ℝ → ℝ) (ε x : ℝ) : ℝ :=
  (g x ^ 2 + deriv g x ^ 2) / (g x * (g x + ε * deriv g x))

namespace IsConvexGauge

theorem hasDerivAt (hg : IsConvexGauge g) (x : ℝ) : HasDerivAt g (deriv g x) x :=
  (hg.contDiff.differentiable two_ne_zero x).hasDerivAt

private theorem contDiff_deriv (hg : IsConvexGauge g) : ContDiff ℝ 1 (deriv g) :=
  (contDiff_succ_iff_deriv.1 hg.contDiff).2.2

theorem hasDerivAt_deriv (hg : IsConvexGauge g) (x : ℝ) :
    HasDerivAt (deriv g) (deriv (deriv g) x) x :=
  (hg.contDiff_deriv.differentiable one_ne_zero x).hasDerivAt

theorem continuous (hg : IsConvexGauge g) : Continuous g := hg.contDiff.continuous

theorem continuous_deriv (hg : IsConvexGauge g) : Continuous (deriv g) :=
  hg.contDiff_deriv.continuous

theorem continuous_deriv_deriv (hg : IsConvexGauge g) : Continuous (deriv (deriv g)) :=
  hg.contDiff_deriv.continuous_deriv_one

theorem continuous_div (hg : IsConvexGauge g) : Continuous fun x => deriv g x / g x :=
  hg.continuous_deriv.div hg.continuous fun x => (hg.pos x).ne'

/-- The logarithmic derivative `g'/g` has the integral zero. -/
theorem integral_div (hg : IsConvexGauge g) (hp : Periodic g ℓ) :
    ∫ x in 0..ℓ, deriv g x / g x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => (hg.hasDerivAt x).log (hg.pos x).ne')
    (hg.continuous_div.intervalIntegrable _ _), hp.eq, sub_self]

/-- The derivative of the curve, `u' = (i - g'/g) u`. -/
theorem hasDerivAt_gaugeCurve (hg : IsConvexGauge g) (x : ℝ) :
    HasDerivAt (gaugeCurve g)
      ((Complex.I - (deriv g x / g x : ℝ)) * gaugeCurve g x) x := by
  have h0 : (g x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hg.pos x).ne'
  refine ((((hasDerivAt_id x).ofReal_comp.mul_const Complex.I).cexp).div
    (hg.hasDerivAt x).ofReal_comp h0).congr_deriv ?_
  simp only [id, gaugeCurve]
  push_cast
  field_simp

theorem periodic_gaugeCurve (hg : IsConvexGauge g) : Periodic (gaugeCurve g) (2 * π) := fun x => by
  have e : ((x + 2 * π : ℝ) : ℂ) * Complex.I = x * Complex.I + 2 * π * Complex.I := by
    push_cast
    ring
  rw [gaugeCurve, e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one, hg.periodic, gaugeCurve]

theorem gaugeCurve_ne_zero (hg : IsConvexGauge g) (x : ℝ) : gaugeCurve g x ≠ 0 :=
  div_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 (hg.pos x).ne')

/-- **The sign of the curvature** is that of `g + g''`: the cross product of `u'` and `u''` is
`(g + g'')/g³`. -/
theorem im_conj_deriv_mul_deriv (hg : IsConvexGauge g) (x : ℝ) :
    (conj (deriv (gaugeCurve g) x) * deriv (deriv (gaugeCurve g)) x).im
      = (g x + deriv (deriv g) x) / g x ^ 3 := by
  have h0 := (hg.pos x).ne'
  have h1 : deriv (gaugeCurve g)
      = fun x => (Complex.I - (deriv g x / g x : ℝ)) * gaugeCurve g x :=
    funext fun x => (hg.hasDerivAt_gaugeCurve x).deriv
  have h2 := ((((hg.hasDerivAt_deriv x).fun_div (hg.hasDerivAt x) h0).ofReal_comp.const_sub
    Complex.I).fun_mul (hg.hasDerivAt_gaugeCurve x)).deriv
  have h3 : Complex.normSq (gaugeCurve g x) = (g x ^ 2)⁻¹ := by
    rw [gaugeCurve, Complex.normSq_div, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, one_div, pow_two]
  have h4 : ∀ (u : ℂ) (q d : ℝ), (conj ((Complex.I - q) * u)
      * (-(d : ℂ) * u + (Complex.I - q) * ((Complex.I - q) * u))).im
        = Complex.normSq u * (d + 1 + q ^ 2) := fun u q d => by
    simp [Complex.normSq_apply]
    ring
  rw [h1, h2, h4, h3]
  field_simp
  ring

/-- **The condition `g + ε g' > 0` holds for every small `ε`.** -/
theorem exists_forall_add_pos (hg : IsConvexGauge g) :
    ∃ r > 0, ∀ ε ∈ Set.Icc (-r) r, ∀ x, 0 < g x + ε * deriv g x := by
  have hp : Periodic (fun x => deriv g x / g x) (2 * π) := fun x => by
    simp only [periodic_deriv hg.periodic x, hg.periodic x]
  obtain ⟨M, hM0, hM⟩ :=
    (hp.isBounded_of_continuous two_pi_pos.ne' hg.continuous_div).exists_pos_norm_le
  refine ⟨(2 * M)⁻¹, by positivity, fun ε hε x => ?_⟩
  have h1 : |ε * (deriv g x / g x)| ≤ 1 / 2 := by
    rw [abs_mul]
    refine (mul_le_mul (abs_le.2 hε) (hM _ ⟨x, rfl⟩) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h2 : g x + ε * deriv g x = g x * (1 + ε * (deriv g x / g x)) := by
    have := (hg.pos x).ne'
    field_simp
  rw [h2]
  exact mul_pos (hg.pos x) (by linarith [neg_le_of_abs_le h1])

section Weight

variable (hg : IsConvexGauge g) (hε : ∀ x, 0 < g x + ε * deriv g x)
include hg hε

theorem gaugeWeight_pos (x : ℝ) : 0 < gaugeWeight g ε x := div_pos (hg.curvature_pos x) (hε x)

theorem continuous_gaugeWeight : Continuous (gaugeWeight g ε) :=
  (hg.continuous.add hg.continuous_deriv_deriv).div
    (hg.continuous.add (hg.continuous_deriv.const_mul ε)) fun x => (hε x).ne'

theorem continuous_gaugeRate : Continuous (gaugeRate g ε) :=
  ((hg.continuous_gaugeWeight hε).const_mul ε).sub (hg.continuous_div.const_mul 2)

/-- `∫ K = ε ∫ μ`. -/
theorem integral_gaugeRate (hp : Periodic g ℓ) :
    ∫ x in 0..ℓ, gaugeRate g ε x = ε * ∫ x in 0..ℓ, gaugeWeight g ε x := by
  have h1 := hg.continuous_gaugeWeight hε
  have h2 := hg.continuous_div
  simp only [gaugeRate]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hg.integral_div hp, mul_zero, sub_zero]

theorem integral_gaugeWeight_pos (hℓ : 0 < ℓ) : 0 < ∫ x in 0..ℓ, gaugeWeight g ε x :=
  intervalIntegral.intervalIntegral_pos_of_pos
    ((hg.continuous_gaugeWeight hε).intervalIntegrable _ _) (hg.gaugeWeight_pos hε) hℓ

/-- **The periodic solution exists** for `ε > 0`. -/
theorem exists_isGaugeSolution (hε0 : 0 < ε) (hℓ : 0 < ℓ) (hp : Periodic g ℓ) :
    ∃ v, IsGaugeSolution g ε ℓ v := by
  obtain ⟨v, h1, h2, h3⟩ := exists_pos_periodic_solution (s := 1) (hg.continuous_gaugeRate hε)
    (periodic_gaugeRate hp ε) hℓ (by
      rw [one_mul, hg.integral_gaugeRate hε hp]
      exact mul_pos hε0 (hg.integral_gaugeWeight_pos hε hℓ))
  exact ⟨v, h1, h2, h3⟩

theorem continuous_gaugeDecay : Continuous (gaugeDecay g ε) := by
  have h1 := hg.continuous
  have h2 := hg.continuous_deriv
  exact Continuous.div (by fun_prop) (by fun_prop) fun x => (mul_pos (hg.pos x) (hε x)).ne'

/-- **The exponential of `∫ K` without the second derivative of `g`**, if `g' = 0` at `0`:
`e^{∫K} = (g + ε g') g(0)²/g³ · exp (ε ∫ (g² + g'²)/(g (g + ε g')))`. -/
theorem exp_periodicPhase_gaugeRate (h0 : deriv g 0 = 0) (x : ℝ) :
    exp (periodicPhase (gaugeRate g ε) x) = (g x + ε * deriv g x) * g 0 ^ 2 / g x ^ 3
      * exp (ε * ∫ y in 0..x, gaugeDecay g ε y) := by
  have hd := hg.continuous_gaugeDecay hε
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
    (f := fun x => log (g x + ε * deriv g x) - 3 * log (g x) + ε * ∫ y in 0..x, gaugeDecay g ε y)
    (f' := gaugeRate g ε) (fun y _ => by
      refine ((((hg.hasDerivAt y).fun_add ((hg.hasDerivAt_deriv y).const_mul ε)).log
        (hε y).ne').sub (((hg.hasDerivAt y).log (hg.pos y).ne').const_mul 3)).add
        (((hd.integral_hasStrictDerivAt 0 y).hasDerivAt).const_mul ε) |>.congr_deriv ?_
      have := (hε y).ne'
      have := (hg.pos y).ne'
      simp only [gaugeRate, gaugeWeight, gaugeDecay]
      generalize hw : g y + ε * deriv g y = w at *
      field_simp
      linear_combination deriv g y * hw) ((hg.continuous_gaugeRate hε).intervalIntegrable _ _)
  have ex := hg.pos x
  rw [intervalIntegral.integral_same, h0, mul_zero, add_zero, add_zero] at h1
  have e : log (g x + ε * deriv g x) - 3 * log (g x) + (ε * ∫ y in 0..x, gaugeDecay g ε y)
      - (log (g 0) - 3 * log (g 0))
      = log (g x + ε * deriv g x) + (2 : ℕ) * log (g 0) - (3 : ℕ) * log (g x)
        + ε * ∫ y in 0..x, gaugeDecay g ε y := by
    push_cast
    ring
  rw [periodicPhase, h1, e, exp_add, exp_sub, exp_add, exp_log (hε x), ← log_pow, ← log_pow,
    exp_log (pow_pos (hg.pos 0) 2), exp_log (pow_pos ex 3)]

end Weight

end IsConvexGauge

namespace IsGaugeSolution

theorem continuous (hv : IsGaugeSolution g ε ℓ v) : Continuous v :=
  continuous_iff_continuousAt.2 fun x => (hv.hasDerivAt x).continuousAt

/-- A solution with the period `ℓ` also has the period `n ℓ`. -/
theorem nat_mul (hv : IsGaugeSolution g ε ℓ v) (n : ℕ) : IsGaugeSolution g ε (n * ℓ) v :=
  ⟨hv.periodic.nat_mul n, hv.pos, hv.hasDerivAt⟩

variable (hv : IsGaugeSolution g ε ℓ v) (hg : IsConvexGauge g)
  (hε : ∀ x, 0 < g x + ε * deriv g x) (hp : Periodic g ℓ)
include hv hg hε hp

omit hp in
/-- The solution in terms of its value at `0`: `v e^{∫K} = v(0) + ∫ e^{∫K}`. -/
theorem mul_exp_eq (x : ℝ) : v x * exp (periodicPhase (gaugeRate g ε) x)
    = v 0 + periodicWeight (gaugeRate g ε) x := by
  have h := periodicWeight_solution_eq (J := -1) (hg.continuous_gaugeRate hε)
    (fun x => (hv.hasDerivAt x).congr_deriv (by ring)) x
  rw [h]
  ring

/-- `∫ 1/v = ε ∫ μ`. -/
theorem integral_inv : ∫ x in 0..ℓ, (v x)⁻¹ = ε * ∫ x in 0..ℓ, gaugeWeight g ε x := by
  have h1 := hg.continuous_gaugeRate hε
  have h2 : Continuous fun x => (v x)⁻¹ := hv.continuous.inv₀ fun x => (hv.pos x).ne'
  have h3 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (f' := fun x => (v x)⁻¹ - gaugeRate g ε x)
    (fun x _ => ((hv.hasDerivAt x).log (hv.pos x).ne').congr_deriv (by
      have := (hv.pos x).ne'
      field_simp)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rwa [hv.periodic.eq, sub_self, intervalIntegral.integral_sub (h2.intervalIntegrable _ _)
    (h1.intervalIntegrable _ _), hg.integral_gaugeRate hε hp, sub_eq_zero] at h3

omit hp in
/-- `ε ∫ v μ = ∫ (1 + 2 v g'/g)`. -/
theorem integral_mul_weight : ε * ∫ x in 0..ℓ, v x * gaugeWeight g ε x
    = ∫ x in 0..ℓ, (1 + 2 * (deriv g x / g x) * v x) := by
  have h1 := hg.continuous_gaugeWeight hε
  have h2 := hv.continuous
  have h3 := hg.continuous_div
  have h4 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (f' := fun x => (1 + 2 * (deriv g x / g x) * v x) - ε * (v x * gaugeWeight g ε x))
    (fun x _ => (hv.hasDerivAt x).congr_deriv (by
      rw [gaugeRate]
      ring)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [hv.periodic.eq, sub_self, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h4
  linarith

end IsGaugeSolution

end PhysicsMath.Mathematics
