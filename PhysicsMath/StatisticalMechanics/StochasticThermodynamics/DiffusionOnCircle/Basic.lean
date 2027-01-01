module

public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.RealDeriv
public import PhysicsMath.Mathematics.TurningMode
public import PhysicsMath.StatisticalMechanics.ActiveMatter.DiffusionRatchet

/-!
# A diffusion on a circle: modes, current and entropy production

A particle diffuses on a circle of length `ℓ` with the drift `f(x)` and the diffusion coefficient
`T(x) > 0`. Its probability density `p(t, x)` obeys the Fokker–Planck equation
`∂ₜp = -∂ₓc` with the current `c = f p - ∂ₓ(T p)`. The stationary density `P` with the constant
current `J` is that of `ActiveMatter/DiffusionRatchet.lean`. `J` is the number of rounds per unit of
time: every phase that grows by `2π` in one round has the mean velocity `2πJ`.

A mode with the exponent `λ` is a solution `Re (e^{λt} q(x))`. For its amplitude relative to the
stationary density, `u = q/P`, the equation becomes `T P u' = J u - c`, `c' = -λ q`, and this is an
equation of `TurningMode.lean`.

## Physical assumptions
The Fokker–Planck equation with the diffusion coefficient inside of both derivatives is the
description of the system; drift and diffusion coefficient are inputs, continuous and periodic. With
another order, `c = g p - T ∂ₓp`, the drift is `g = f - T'`, so for a differentiable `T` nothing is
lost. The entropy production is the usual one of a diffusion, `σ = ∫ J²/(T P)`.

## Main definitions
- `SolvesFokkerPlanck f T p c`, `IsDiffusionMode f T ℓ lam q c`
- `entropyProduction T P J ℓ`

## Main results
- `IsDiffusionMode.solves`: `Re (e^{λt} q)` solves the Fokker–Planck equation
- `integral_force_div_temperature_eq`: `∫ f/T = J ∫ 1/(T P)`
- `entropyProduction_eq`: `σ = J ∫ f/T`: the entropy production per round is the affinity `∫ f/T`
- `integral_generator_phase`: **the mean velocity of a phase is `2πJ`**
- `IsDiffusionMode.isPeriodicMode`: the equation of the amplitude `q/P`
- `IsDiffusionMode.re_neg`: every mode with `λ ≠ 0` decays; no mode grows (`re_nonpos`)

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Complex Function

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

variable {f T P : ℝ → ℝ} {ℓ J : ℝ} {lam : ℂ} {q c : ℝ → ℂ}

/-- **The Fokker–Planck equation** `∂ₜp = -∂ₓc` with the current `c = f p - ∂ₓ(T p)`. -/
structure SolvesFokkerPlanck (f T : ℝ → ℝ) (p c : ℝ → ℝ → ℝ) : Prop where
  /-- `∂ₓ(T p) = f p - c`. -/
  current : ∀ t x, HasDerivAt (fun y => T y * p t y) (f x * p t x - c t x) x
  /-- The conservation of probability, `∂ₓc = -∂ₜp`. -/
  continuity : ∀ t x, ∃ d, HasDerivAt (fun s => p s x) d t ∧ HasDerivAt (c t) (-d) x

/-- **A mode of the diffusion** with the exponent `λ`: a periodic `q ≠ 0` with the current `c` and
`∂ₓ(T q) = f q - c`, `∂ₓc = -λ q`. -/
structure IsDiffusionMode (f T : ℝ → ℝ) (ℓ : ℝ) (lam : ℂ) (q c : ℝ → ℂ) : Prop where
  ne_zero : q ≠ 0
  periodic : Periodic q ℓ
  current : ∀ x, HasDerivAt (fun y => T y * q y) (f x * q x - c x) x
  continuity : ∀ x, HasDerivAt c (-(lam * q x)) x

/-- **A mode is a solution** `Re (e^{λt} q(x))` of the Fokker–Planck equation. -/
theorem IsDiffusionMode.solves (h : IsDiffusionMode f T ℓ lam q c) :
    SolvesFokkerPlanck f T (fun t x => (exp (lam * t) * q x).re)
      fun t x => (exp (lam * t) * c x).re where
  current t x := by
    have h1 := reCLM.hasFDerivAt.comp_hasDerivAt x ((h.current x).const_mul (exp (lam * t)))
    refine (h1.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · simp only [Function.comp_apply, reCLM_apply]
      rw [mul_left_comm, re_ofReal_mul]
    · rw [reCLM_apply, mul_sub, mul_left_comm, sub_re, re_ofReal_mul]
  continuity t x := by
    refine ⟨(lam * exp (lam * t) * q x).re, ?_, ?_⟩
    · have h1 : HasDerivAt (fun s : ℝ => exp (lam * s)) (lam * exp (lam * t)) t :=
        (((hasDerivAt_id t).ofReal_comp.const_mul lam).cexp).congr_deriv (by
          simp only [id, ofReal_one]
          ring)
      exact reCLM.hasFDerivAt.comp_hasDerivAt t (h1.mul_const (q x))
    · refine (reCLM.hasFDerivAt.comp_hasDerivAt x
        ((h.continuity x).const_mul (exp (lam * t)))).congr_deriv ?_
      rw [reCLM_apply, ← neg_re]
      congr 1
      ring

/-- **The entropy production** of the stationary state, `σ = ∫ J²/(T P)` over the circle. -/
noncomputable def entropyProduction (T P : ℝ → ℝ) (J ℓ : ℝ) : ℝ := ∫ x in 0..ℓ, J ^ 2 / (T x * P x)

theorem entropyProduction_eq_mul : entropyProduction T P J ℓ
    = J ^ 2 * ∫ x in 0..ℓ, (T x * P x)⁻¹ := by
  simp only [entropyProduction, div_eq_mul_inv, intervalIntegral.integral_const_mul]

/-- The density of a stationary state is continuous. -/
theorem continuous_stationary (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J) :
    Continuous P :=
  ((continuous_iff_continuousAt.2 fun x => (hP.current x).continuousAt).div
    h.continuous_temperature fun x => (h.temperature_pos x).ne').congr fun x =>
      mul_div_cancel_left₀ _ (h.temperature_pos x).ne'

/-- **The affinity is the current times** `∫ 1/(T P)`: `∫ f/T = J ∫ 1/(T P)`. -/
theorem integral_force_div_temperature_eq (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    ∫ x in 0..ℓ, f x / T x = J * ∫ x in 0..ℓ, (T x * P x)⁻¹ := by
  have hT := h.temperature_pos
  have hp := hP.pos h h1
  have hc := continuous_stationary h hP
  have hf : Continuous fun x => f x / T x :=
    h.continuous_force.div h.continuous_temperature fun x => (hT x).ne'
  have hk : Continuous fun x => (T x * P x)⁻¹ :=
    (h.continuous_temperature.mul hc).inv₀ fun x => (mul_pos (hT x) (hp x)).ne'
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (f' := fun x => f x / T x - J * (T x * P x)⁻¹)
    (fun x _ => ((hP.current x).log (mul_pos (hT x) (hp x)).ne').congr_deriv (by
      have := (hT x).ne'
      have := (hp x).ne'
      field_simp)) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h.periodic_temperature.eq, hP.periodic.eq, sub_self, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h2
  exact sub_eq_zero.1 h2

/-- **The entropy production is the current times the affinity** `∫ f/T`. -/
theorem entropyProduction_eq (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J)
    (h1 : ∫ x in 0..ℓ, P x = 1) :
    entropyProduction T P J ℓ = J * ∫ x in 0..ℓ, f x / T x := by
  rw [entropyProduction_eq_mul, integral_force_div_temperature_eq h hP h1]
  ring

/-- **The mean velocity of a phase is `2πJ`**: the mean of `f φ' + T φ''`, the velocity of a
function `φ` of the position, is the same for every phase `φ` that grows by `2π` in one round. -/
theorem integral_generator_phase (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (hper : ∀ x, φ (x + ℓ) = φ x + 2 * Real.pi) :
    ∫ x in 0..ℓ, (f x * deriv φ x + T x * deriv (deriv φ) x) * P x = 2 * Real.pi * J := by
  have hc := continuous_stationary h hP
  have hf := h.continuous_force
  have hT := h.continuous_temperature
  have hφ1 : ContDiff ℝ 1 (deriv φ) := (contDiff_succ_iff_deriv.1 hφ).2.2
  have hc1 : Continuous (deriv φ) := hφ1.continuous
  have hc2 : Continuous (deriv (deriv φ)) := hφ1.continuous_deriv_one
  have hp1 : deriv φ ℓ = deriv φ 0 := by
    have h1 : (fun x => φ (x + ℓ)) = fun x => φ x + 2 * Real.pi := funext hper
    have h2 := congrFun (congrArg deriv h1) 0
    rwa [deriv_comp_add_const, deriv_add_const, zero_add] at h2
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (f' := fun x => (f x * deriv φ x + T x * deriv (deriv φ) x) * P x - J * deriv φ x)
    (fun x _ => ((hP.current x).mul
      (hφ1.differentiable one_ne_zero x).hasDerivAt).congr_deriv (by ring))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [Pi.mul_apply, Pi.mul_apply, h.periodic_temperature.eq, hP.periodic.eq, hp1, sub_self,
    intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_deriv_eq_sub
      (fun x _ => hφ.differentiable two_ne_zero x) (hc1.intervalIntegrable _ _)] at h2
  have h3 := hper 0
  rw [zero_add] at h3
  rw [sub_eq_zero.1 h2, h3]
  ring

namespace IsDiffusionMode

theorem continuous (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ) :
    Continuous q := by
  have hT : ∀ x, (T x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (h.temperature_pos x).ne'
  exact ((continuous_iff_continuousAt.2 fun x => (hq.current x).continuousAt).div
    (continuous_ofReal.comp h.continuous_temperature) hT).congr fun x =>
      mul_div_cancel_left₀ _ (hT x)

private theorem periodic_current (hq : IsDiffusionMode f T ℓ lam q c)
    (h : IsRatchetLandscape f T ℓ) : Periodic c ℓ := fun x => by
  have hp : Periodic (fun y => (T y : ℂ) * q y) ℓ := fun y => by
    simp only [h.periodic_temperature y, hq.periodic y]
  have h1 := periodic_deriv hp x
  rw [(hq.current _).deriv, (hq.current _).deriv, h.periodic_force, hq.periodic] at h1
  exact sub_right_injective h1

/-- **The equation of the amplitude** `u = q/P`: `T P u' = J u - c` and `c' = -λ P u`. -/
theorem isPeriodicMode (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hP : IsStationaryRatchet f T ℓ P J) (h1 : ∫ x in 0..ℓ, P x = 1) :
    IsPeriodicMode ℓ (-J) (fun x => (T x * P x)⁻¹) P lam (fun x => q x / P x)
      fun x => J * (q x / P x) - c x := by
  have hT := h.temperature_pos
  have hp := hP.pos h h1
  have hc := continuous_stationary h hP
  have hT0 : ∀ x, (T x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (hT x).ne'
  have hp0 : ∀ x, (P x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (hp x).ne'
  have hu : ∀ x, HasDerivAt (fun x => q x / P x)
      (((T x * P x)⁻¹ : ℝ) * (J * (q x / P x) - c x)) x := fun x => by
    have h2 := (hq.current x).div (hP.current x).ofReal_comp
      (ofReal_ne_zero.2 (mul_pos (hT x) (hp x)).ne')
    refine (h2.congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
    · have := hT0 y
      have := hp0 y
      simp only [Pi.div_apply]
      push_cast
      field_simp
    · have := hT0 x
      have := hp0 x
      push_cast
      field_simp
      ring
  exact
    { length_pos := h.period_pos
      continuous_speed := (h.continuous_temperature.mul hc).inv₀ fun x =>
        (mul_pos (hT x) (hp x)).ne'
      continuous_weight := hc
      periodic_speed := fun x => by simp only [h.periodic_temperature x, hP.periodic x]
      periodic_weight := hP.periodic
      speed_pos := fun x => inv_pos.2 (mul_pos (hT x) (hp x))
      weight_pos := hp
      ne_zero := fun h0 => hq.ne_zero (funext fun x =>
        (div_eq_zero_iff.1 (congrFun h0 x)).resolve_right (hp0 x))
      periodic := fun x => by simp only [hq.periodic x, hP.periodic x]
      periodic_velocity := fun x => by
        simp only [hq.periodic x, hP.periodic x, hq.periodic_current h x]
      hasDerivAt_u := hu
      hasDerivAt_v := fun x => (((hu x).const_mul (J : ℂ)).sub (hq.continuity x)).congr_deriv (by
        have := hp0 x
        rw [mul_div_cancel₀ _ this]
        push_cast
        ring) }

/-- **Every mode with `λ ≠ 0` decays.** -/
theorem re_neg (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ)
    (hlam : lam ≠ 0) : lam.re < 0 := by
  obtain ⟨P, J, hP, h1⟩ := exists_stationaryRatchet h
  exact (hq.isPeriodicMode h hP h1).re_neg hlam

/-- No mode grows. -/
theorem re_nonpos (hq : IsDiffusionMode f T ℓ lam q c) (h : IsRatchetLandscape f T ℓ) :
    lam.re ≤ 0 := by
  rcases eq_or_ne lam 0 with h0 | h0
  · simp [h0]
  · exact (hq.re_neg h h0).le

end IsDiffusionMode

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
