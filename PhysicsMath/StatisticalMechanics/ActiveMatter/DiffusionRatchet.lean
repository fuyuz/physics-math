module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.PeriodicLinearEquation

/-!
# Brownian ratchets: no current in equilibrium, and motion from a modulated temperature

A particle diffuses on a line with the force `f(x)` (mobility `1`) and the temperature `T(x)`, both
with the period `ℓ`. Its stationary density has the period `ℓ` and the constant current
`J = f P - (T P)'`.

There is exactly one stationary density with `∫₀^ℓ P = 1`, it is positive, and the current has the
sign of `∫₀^ℓ f/T`.

* **Equilibrium** (`f = F - V'` with a constant force `F`, constant `T`): the current has the sign
  of `F`. Without the force there is none, however asymmetric the periodic potential `V` is.
* **A temperature that depends on the place** (Büttiker, Landauer): for `f = -V'` the current has
  the sign of `-∫ V'/T`, which in general is not zero. An explicit potential and temperature with a
  current are given.

## Physical assumptions
The stationary Fokker–Planck equation `J = f P - (T P)'` is the description of the system; the
force and the temperature are inputs. For a temperature that depends on the place this is the form
of Büttiker (the temperature stands inside the derivative); it is an input, not derived from a
Langevin equation.

Not covered: time dependent potentials, inertia, and the approach to the stationary state.

## Main definitions
- `IsStationaryRatchet`: a periodic density with constant current

## Main results
- `IsStationaryRatchet.current_formula`
- `IsStationaryRatchet.pos`, `IsStationaryRatchet.current_pos_iff`, `current_eq_zero_iff`
- `exists_stationaryRatchet`, `IsStationaryRatchet.unique`
- `IsStationaryRatchet.current_pos_iff_force`, `current_eq_zero_of_no_force`: equilibrium
- `IsStationaryRatchet.current_pos_iff_temperature`, `exists_buettiker_landauer_motor`

## References
- M. Büttiker, *Transport as a consequence of state-dependent diffusion*, Z. Phys. B **68**, 161
  (1987)
- M. O. Magnasco, *Forced thermal ratchets*, Phys. Rev. Lett. **71**, 1477 (1993)
-/

@[expose] public section

open Real Function intervalIntegral MeasureTheory

namespace PhysicsMath.StatisticalMechanics.ActiveMatter

open Mathematics

variable {f T P P₁ P₂ V : ℝ → ℝ} {ℓ J J₁ J₂ F θ : ℝ}

/-- **A stationary ratchet**: a density with the period `ℓ` whose current `f P - (T P)'` is the
constant `J`. -/
structure IsStationaryRatchet (f T : ℝ → ℝ) (ℓ : ℝ) (P : ℝ → ℝ) (J : ℝ) : Prop where
  periodic : Periodic P ℓ
  /-- `(T P)' = f P - J`. -/
  current : ∀ x, HasDerivAt (fun y => T y * P y) (f x * P x - J) x

/-- The force and the temperature of a ratchet: continuous, with the period `ℓ > 0`, and a positive
temperature. -/
structure IsRatchetLandscape (f T : ℝ → ℝ) (ℓ : ℝ) : Prop where
  period_pos : 0 < ℓ
  continuous_force : Continuous f
  continuous_temperature : Continuous T
  periodic_force : Periodic f ℓ
  periodic_temperature : Periodic T ℓ
  temperature_pos : ∀ x, 0 < T x

private theorem continuous_slope (h : IsRatchetLandscape f T ℓ) :
    Continuous fun x => -(f x / T x) :=
  (h.continuous_force.div h.continuous_temperature fun x => (h.temperature_pos x).ne').neg

private theorem ode (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J) (x : ℝ) :
    HasDerivAt (fun y => T y * P y) (-(-(f x / T x) * (T x * P x)) - J) x := by
  refine (hP.current x).congr_deriv ?_
  have := (h.temperature_pos x).ne'
  field_simp

private theorem periodicQ (h : IsRatchetLandscape f T ℓ) (hP : IsStationaryRatchet f T ℓ P J) :
    Periodic (fun y => T y * P y) ℓ := fun x => by
  simp only [h.periodic_temperature x, hP.periodic x]

private theorem phase_period :
    periodicPhase (fun x => -(f x / T x)) ℓ = -∫ x in 0..ℓ, f x / T x :=
  intervalIntegral.integral_neg

/-- **The current of a stationary ratchet**: with `Φ(x) = -∫₀ˣ f/T`,
`J ∫₀^ℓ e^Φ = T(0) P(0) (1 - e^{Φ(ℓ)})`. -/
theorem IsStationaryRatchet.current_formula (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) :
    J * ∫ x in 0..ℓ, exp (-∫ y in 0..x, f y / T y)
      = T 0 * P 0 * (1 - exp (-∫ x in 0..ℓ, f x / T x)) := by
  have := periodic_current_eq (continuous_slope h) (ode h hP) (periodicQ h hP)
  rw [phase_period] at this
  simpa only [periodicWeight, periodicPhase, intervalIntegral.integral_neg] using this

/-- A stationary density that is positive at one place is positive everywhere. -/
private theorem pos_of_pos_zero (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) (h0 : 0 < P 0) (x : ℝ) : 0 < P x :=
  pos_of_mul_pos_right (periodic_solution_pos (continuous_slope h) (ode h hP) (periodicQ h hP)
    h.period_pos (mul_pos (h.temperature_pos 0) h0) x) (h.temperature_pos x).le

private theorem continuous_density (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) : Continuous P := by
  have hQ : Continuous fun y => T y * P y :=
    continuous_iff_continuousAt.2 fun x => (hP.current x).continuousAt
  exact (hQ.div h.continuous_temperature fun x => (h.temperature_pos x).ne').congr fun x =>
    mul_div_cancel_left₀ _ (h.temperature_pos x).ne'

private theorem neg (hP : IsStationaryRatchet f T ℓ P J) :
    IsStationaryRatchet f T ℓ (fun x => -P x) (-J) where
  periodic x := by simp only [hP.periodic x]
  current x := by
    have := (hP.current x).neg
    refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
    exact Filter.Eventually.of_forall fun y => mul_neg _ _

/-- The integral of a stationary density over a period has the sign of its value at `0`; if that
vanishes, the density and the current vanish. -/
private theorem trichotomy (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) :
    (0 < P 0 ∧ 0 < ∫ x in 0..ℓ, P x) ∨ (P 0 < 0 ∧ ∫ x in 0..ℓ, P x < 0)
      ∨ ((∀ x, P x = 0) ∧ J = 0) := by
  have key : ∀ {Q : ℝ → ℝ} {I : ℝ}, IsStationaryRatchet f T ℓ Q I → 0 < Q 0 →
      0 < ∫ x in 0..ℓ, Q x := fun hQ h0 =>
    intervalIntegral_pos_of_pos ((continuous_density hQ h).intervalIntegrable _ _)
      (pos_of_pos_zero hQ h h0) h.period_pos
  rcases lt_trichotomy (P 0) 0 with h0 | h0 | h0
  · refine .inr (.inl ⟨h0, ?_⟩)
    have := key (neg hP) (neg_pos.2 h0)
    rwa [intervalIntegral.integral_neg, neg_pos] at this
  · refine .inr (.inr ?_)
    have hg := continuous_slope h
    have hJ : J = 0 := by
      have := periodic_current_eq hg (ode h hP) (periodicQ h hP)
      rw [h0, mul_zero, zero_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (periodicWeight_pos hg h.period_pos).ne'
    refine ⟨fun x => ?_, hJ⟩
    have := periodicWeight_solution_eq hg (ode h hP) x
    rw [h0, mul_zero, hJ, zero_mul, sub_zero] at this
    exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right (exp_pos _).ne')).resolve_left
      (h.temperature_pos x).ne'
  · exact .inl ⟨h0, key hP h0⟩

private theorem pos_zero (hP : IsStationaryRatchet f T ℓ P J) (h : IsRatchetLandscape f T ℓ)
    (h1 : ∫ x in 0..ℓ, P x = 1) : 0 < P 0 := by
  rcases trichotomy hP h with ⟨h0, -⟩ | ⟨-, hi⟩ | ⟨h0, -⟩
  · exact h0
  · linarith
  · simp [h0] at h1

/-- **A normalized stationary density is positive.** -/
theorem IsStationaryRatchet.pos (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) (h1 : ∫ x in 0..ℓ, P x = 1) (x : ℝ) : 0 < P x :=
  pos_of_pos_zero hP h (pos_zero hP h h1) x

/-- **The current has the sign of `∫₀^ℓ f/T`.** -/
theorem IsStationaryRatchet.current_pos_iff (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) (h1 : ∫ x in 0..ℓ, P x = 1) :
    0 < J ↔ 0 < ∫ x in 0..ℓ, f x / T x := by
  have hg := continuous_slope h
  have e := periodic_current_eq hg (ode h hP) (periodicQ h hP)
  rw [phase_period] at e
  have hQ := mul_pos (h.temperature_pos 0) (pos_zero hP h h1)
  rw [← mul_pos_iff_of_pos_right (periodicWeight_pos hg h.period_pos), e,
    mul_pos_iff_of_pos_left hQ, sub_pos, exp_lt_one_iff, neg_lt_zero]

/-- **The current vanishes exactly if `∫₀^ℓ f/T = 0`.** -/
theorem IsStationaryRatchet.current_eq_zero_iff (hP : IsStationaryRatchet f T ℓ P J)
    (h : IsRatchetLandscape f T ℓ) (h1 : ∫ x in 0..ℓ, P x = 1) :
    J = 0 ↔ ∫ x in 0..ℓ, f x / T x = 0 := by
  have hg := continuous_slope h
  have e := periodic_current_eq hg (ode h hP) (periodicQ h hP)
  rw [phase_period] at e
  have hQ := (mul_pos (h.temperature_pos 0) (pos_zero hP h h1)).ne'
  have hI := (periodicWeight_pos hg h.period_pos).ne'
  rw [← mul_left_inj' hI, zero_mul, e, mul_eq_zero, or_iff_right hQ, sub_eq_zero, eq_comm,
    exp_eq_one_iff, neg_eq_zero]

/-- **The stationary density exists**, with `∫₀^ℓ P = 1`. -/
theorem exists_stationaryRatchet (h : IsRatchetLandscape f T ℓ) :
    ∃ P J, IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 := by
  obtain ⟨Q, J, hper, h0, hQ⟩ := exists_periodic_solution (g := fun x => -(f x / T x))
    (continuous_slope h) (fun x => by
      simp only [h.periodic_force x, h.periodic_temperature x]) h.period_pos 1
  have hT := fun x => (h.temperature_pos x).ne'
  -- normalize
  have hsol : ∀ c : ℝ, IsStationaryRatchet f T ℓ (fun x => c * Q x / T x) (c * J) := fun c =>
    { periodic := fun x => by simp only [hper x, h.periodic_temperature x]
      current := fun x => by
        have e : (fun y => T y * (c * Q y / T y)) = fun y => c * Q y :=
          funext fun y => mul_div_cancel₀ _ (hT y)
        rw [e]
        refine ((hQ x).const_mul c).congr_deriv ?_
        have := hT x
        field_simp }
  have h1 := hsol 1
  have hZ : 0 < ∫ x in 0..ℓ, 1 * Q x / T x := by
    refine intervalIntegral_pos_of_pos ((continuous_density h1 h).intervalIntegrable _ _)
      (pos_of_pos_zero h1 h ?_) h.period_pos
    rw [h0, one_mul]
    exact div_pos one_pos (h.temperature_pos 0)
  refine ⟨_, _, hsol (∫ x in 0..ℓ, 1 * Q x / T x)⁻¹, ?_⟩
  simp only [one_mul] at hZ ⊢
  simp only [mul_div_assoc, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ hZ.ne'

/-- **The stationary density is unique**, and so is the current. -/
theorem IsStationaryRatchet.unique (h₁ : IsStationaryRatchet f T ℓ P₁ J₁)
    (h₂ : IsStationaryRatchet f T ℓ P₂ J₂) (h : IsRatchetLandscape f T ℓ)
    (n₁ : ∫ x in 0..ℓ, P₁ x = 1) (n₂ : ∫ x in 0..ℓ, P₂ x = 1) : P₁ = P₂ ∧ J₁ = J₂ := by
  have hd : IsStationaryRatchet f T ℓ (fun x => P₁ x - P₂ x) (J₁ - J₂) :=
    { periodic := fun x => by simp only [h₁.periodic x, h₂.periodic x]
      current := fun x => by
        have := (h₁.current x).sub (h₂.current x)
        refine (this.congr_of_eventuallyEq ?_).congr_deriv (by ring)
        exact Filter.Eventually.of_forall fun y => mul_sub _ _ _ }
  have h0 : ∫ x in 0..ℓ, (P₁ x - P₂ x) = 0 := by
    rw [intervalIntegral.integral_sub ((continuous_density h₁ h).intervalIntegrable _ _)
      ((continuous_density h₂ h).intervalIntegrable _ _), n₁, n₂, sub_self]
  rcases trichotomy hd h with ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨hP, hJ⟩
  · exact absurd h0 hi.ne'
  · exact absurd h0 hi.ne
  · exact ⟨funext fun x => sub_eq_zero.1 (hP x), sub_eq_zero.1 hJ⟩

/-! ### Equilibrium: a constant temperature -/

private theorem periodic_deriv (hV : Periodic V ℓ) : Periodic (deriv V) ℓ := fun x => by
  rw [← deriv_comp_add_const, funext hV]

private theorem integral_deriv_period (hV : ContDiff ℝ 1 V) (hper : Periodic V ℓ) (x : ℝ) :
    ∫ y in 0..ℓ, deriv V y = 0 ∧ ∫ y in 0..x, deriv V y = V x - V 0 := by
  have key : ∀ b, ∫ y in 0..b, deriv V y = V b - V 0 := fun b =>
    integral_deriv_eq_sub (fun y _ => hV.differentiable one_ne_zero y)
      (hV.continuous_deriv_one.intervalIntegrable _ _)
  refine ⟨?_, key x⟩
  rw [key, sub_eq_zero]
  simpa using hper 0

private theorem isRatchetLandscape_potential (hℓ : 0 < ℓ) (hV : ContDiff ℝ 1 V)
    (hper : Periodic V ℓ) (hθ : 0 < θ) (F : ℝ) :
    IsRatchetLandscape (fun x => F - deriv V x) (fun _ => θ) ℓ where
  period_pos := hℓ
  continuous_force := continuous_const.sub hV.continuous_deriv_one
  continuous_temperature := continuous_const
  periodic_force x := by simp only [periodic_deriv hper x]
  periodic_temperature _ := rfl
  temperature_pos _ := hθ

private theorem integral_potential (hV : ContDiff ℝ 1 V) (hper : Periodic V ℓ) (F θ : ℝ) :
    ∫ x in 0..ℓ, (F - deriv V x) / θ = F * ℓ / θ := by
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
    (hV.continuous_deriv_one.intervalIntegrable _ _), (integral_deriv_period hV hper 0).1,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- **In a potential with a constant temperature the current has the sign of the constant
force.** -/
theorem IsStationaryRatchet.current_pos_iff_force
    (hP : IsStationaryRatchet (fun x => F - deriv V x) (fun _ => θ) ℓ P J) (hℓ : 0 < ℓ)
    (hV : ContDiff ℝ 1 V) (hper : Periodic V ℓ) (hθ : 0 < θ)
    (h1 : ∫ x in 0..ℓ, P x = 1) : 0 < J ↔ 0 < F := by
  rw [hP.current_pos_iff (isRatchetLandscape_potential hℓ hV hper hθ F) h1,
    integral_potential hV hper, div_pos_iff_of_pos_right hθ, mul_pos_iff_of_pos_right hℓ]

/-- **No current in equilibrium**: without a constant force, a periodic potential drives no
current, however asymmetric it is. -/
theorem IsStationaryRatchet.current_eq_zero_of_no_force
    (hP : IsStationaryRatchet (fun x => -deriv V x) (fun _ => θ) ℓ P J) (hℓ : 0 < ℓ)
    (hV : ContDiff ℝ 1 V) (hper : Periodic V ℓ) (hθ : 0 < θ)
    (h1 : ∫ x in 0..ℓ, P x = 1) : J = 0 := by
  have e : (fun x => -deriv V x) = fun x => 0 - deriv V x := funext fun x => (zero_sub _).symm
  rw [e] at hP
  rw [hP.current_eq_zero_iff (isRatchetLandscape_potential hℓ hV hper hθ 0) h1,
    integral_potential hV hper, zero_mul, zero_div]

/-- **The current in a tilted periodic potential**:
`J ∫₀^ℓ e^{(V - F x)/T} = T P(0) e^{V(0)/T} (1 - e^{-F ℓ/T})`. -/
theorem IsStationaryRatchet.current_formula_potential
    (hP : IsStationaryRatchet (fun x => F - deriv V x) (fun _ => θ) ℓ P J) (hℓ : 0 < ℓ)
    (hV : ContDiff ℝ 1 V) (hper : Periodic V ℓ) (hθ : 0 < θ) :
    J * ∫ x in 0..ℓ, exp ((V x - F * x) / θ)
      = θ * P 0 * exp (V 0 / θ) * (1 - exp (-(F * ℓ) / θ)) := by
  have h := hP.current_formula (isRatchetLandscape_potential hℓ hV hper hθ F)
  have e : ∀ x, exp (-∫ y in 0..x, (F - deriv V y) / θ)
      = exp (-(V 0 / θ)) * exp ((V x - F * x) / θ) := fun x => by
    rw [← exp_add, intervalIntegral.integral_div, intervalIntegral.integral_sub
      intervalIntegrable_const (hV.continuous_deriv_one.intervalIntegrable _ _),
      (integral_deriv_period hV hper x).2, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    ring_nf
  simp only [e, integral_potential hV hper] at h
  rw [intervalIntegral.integral_const_mul, ← neg_div, ← neg_div] at h
  have h1 : exp (V 0 / θ) * exp (-V 0 / θ) = 1 := by
    rw [← exp_add, ← add_div, add_neg_cancel, zero_div, exp_zero]
  linear_combination exp (V 0 / θ) * h
    - (J * ∫ x in 0..ℓ, exp ((V x - F * x) / θ)) * h1

/-! ### A temperature that depends on the place -/

/-- **The motor of Büttiker and Landauer**: in the periodic potential `V` with the temperature
`T(x)`, the current is positive exactly if `∫₀^ℓ V'/T < 0`. -/
theorem IsStationaryRatchet.current_pos_iff_temperature
    (hP : IsStationaryRatchet (fun x => -deriv V x) T ℓ P J)
    (h : IsRatchetLandscape (fun x => -deriv V x) T ℓ) (h1 : ∫ x in 0..ℓ, P x = 1) :
    0 < J ↔ ∫ x in 0..ℓ, deriv V x / T x < 0 := by
  rw [hP.current_pos_iff h h1]
  simp only [neg_div, intervalIntegral.integral_neg, neg_pos]

/-- **There are such motors**: a potential and a temperature with the period `1` whose stationary
current is negative. -/
theorem exists_buettiker_landauer_motor :
    ∃ V T : ℝ → ℝ, IsRatchetLandscape (fun x => -deriv V x) T 1 ∧ Periodic V 1 ∧
      ∀ P J, IsStationaryRatchet (fun x => -deriv V x) T 1 P J → ∫ x in (0)..1, P x = 1 →
        J < 0 := by
  set V : ℝ → ℝ := fun x => sin (2 * π * x) / (2 * π) with hVdef
  set T : ℝ → ℝ := fun x => (1 + cos (2 * π * x) / 2)⁻¹ with hTdef
  have hden : ∀ x : ℝ, 0 < 1 + cos (2 * π * x) / 2 := fun x => by
    linarith [neg_one_le_cos (2 * π * x)]
  have hVd : ∀ x, HasDerivAt V (cos (2 * π * x)) x := fun x => by
    refine (((hasDerivAt_id x).const_mul (2 * π)).sin.div_const (2 * π)).congr_deriv ?_
    have := pi_ne_zero
    simp only [id]
    field_simp
  have hV' : deriv V = fun x => cos (2 * π * x) := funext fun x => (hVd x).deriv
  have hper : ∀ x : ℝ, 2 * π * (x + 1) = 2 * π * x + 2 * π := fun x => by ring
  have hland : IsRatchetLandscape (fun x => -deriv V x) T 1 :=
    { period_pos := one_pos
      continuous_force := by
        rw [hV']
        fun_prop
      continuous_temperature := Continuous.inv₀ (by fun_prop) fun x => (hden x).ne'
      periodic_force := fun x => by simp only [hV', hper, cos_add_two_pi]
      periodic_temperature := fun x => by simp only [hTdef, hper, cos_add_two_pi]
      temperature_pos := fun x => inv_pos.2 (hden x) }
  refine ⟨V, T, hland, fun x => by simp only [hVdef, hper, sin_add_two_pi], fun P J hP h1 => ?_⟩
  have hint : ∫ x in (0)..1, -deriv V x / T x = -(1 / 4) := by
    have hG : ∀ x, HasDerivAt (fun x => -(sin (2 * π * x) / (2 * π) + x / 4
        + sin (4 * π * x) / (16 * π))) (-deriv V x / T x) x := fun x => by
      have a := ((hasDerivAt_id x).const_mul (2 * π)).sin.div_const (2 * π)
      have b := (hasDerivAt_id x).div_const 4
      have c := ((hasDerivAt_id x).const_mul (4 * π)).sin.div_const (16 * π)
      refine ((a.add b).add c).neg.congr_deriv ?_
      have h4 : cos (4 * π * x) = 2 * cos (2 * π * x) ^ 2 - 1 := by
        rw [← cos_two_mul]
        ring_nf
      have := pi_ne_zero
      rw [hV']
      simp only [hTdef, id, div_inv_eq_mul, mul_one, h4]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun x _ => hG x)
      (Continuous.intervalIntegrable (hland.continuous_force.div hland.continuous_temperature
        fun x => (hland.temperature_pos x).ne') _ _)]
    have s2 : sin (2 * π) = 0 := sin_two_pi
    have s4 : sin (4 * π) = 0 := by
      simpa using sin_nat_mul_pi 4
    simp only [mul_one, mul_zero, sin_zero, s2, s4, zero_div, add_zero, zero_add, neg_zero,
      sub_zero]
  have hne : J ≠ 0 := fun h0 => by
    have := (hP.current_eq_zero_iff hland h1).1 h0
    rw [hint] at this
    norm_num at this
  refine lt_of_le_of_ne (not_lt.1 fun h0 => ?_) hne
  have := (hP.current_pos_iff hland h1).1 h0
  rw [hint] at this
  norm_num at this

end PhysicsMath.StatisticalMechanics.ActiveMatter
