module

public import PhysicsMath.Mathematics.PeriodicLinearEquation
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle.CostOfClock

/-!
# The form with the frequency fails for a mode that turns twice

For modes with `λ_R ≤ λ_I` of a diffusion on a circle the inequality `σ ≥ (2πJ)²/λ_R` holds for any
number of turns, but `σ ≥ λ_I²/λ_R` is proved in `CostOfClock.lean` only for modes that turn once.
This condition is needed: here is a diffusion with a mode that turns twice, with `λ = -1 + i` and
`σ < 1 = λ_I²/λ_R`.

On the circle of length `4π` the amplitude of the mode relative to the stationary density is
`u = exp (∫ (1 - τ) + i ∫ τ)` with `τ(x) = 1 + sin (x/2)/50`. The function `w = Λ T P`, where `-1/Λ`
is the current, is the periodic solution of `w' = (2τ² - 1) w - 1`, and
`T = 1/μ` with `μ = τ' + τ - 2τ² + 2τ³`. Then `σ = ∫ 1/w / ∫ w μ`. The comparison of the two
integrals uses a trigonometric polynomial `ψ` with `ψ' + (2τ² - 1) ψ ≤ μ`.

## Physical assumptions
Those of `Basic.lean`; drift and diffusion coefficient are constructed.

Not covered: whether such a mode can be the slowest one of its diffusion; for a ring of states a
slowest mode always turns once (`CoherentOscillations/Winding.lean`).

## Main results
- `exists_entropyProduction_lt_of_two_turns`: **a mode that turns twice, with `λ_R = λ_I` and
  `σ < λ_I²/λ_R`**

## References
- A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic
  oscillators*, Phys. Rev. E **114**, L012104 (2026)
-/

@[expose] public section

open Complex Function

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle

open ActiveMatter Mathematics

/-- The angular rate `τ` of the mode. -/
private noncomputable def rate (x : ℝ) : ℝ := 1 + Real.sin (x / 2) / 50

/-- The weight `μ = τ' + τ - 2τ² + 2τ³`, the inverse of the diffusion coefficient. -/
private noncomputable def weight (x : ℝ) : ℝ :=
  Real.cos (x / 2) / 100 + rate x - 2 * rate x ^ 2 + 2 * rate x ^ 3

private theorem hasDerivAt_sin_half (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.sin (x / 2)) (Real.cos (x / 2) / 2) x :=
  (((hasDerivAt_id x).div_const 2).sin).congr_deriv (by simp only [id]; ring)

private theorem hasDerivAt_cos_half (x : ℝ) :
    HasDerivAt (fun x : ℝ => Real.cos (x / 2)) (-(Real.sin (x / 2) / 2)) x :=
  (((hasDerivAt_id x).div_const 2).cos).congr_deriv (by simp only [id]; ring)

private theorem hasDerivAt_rate (x : ℝ) : HasDerivAt rate (Real.cos (x / 2) / 100) x :=
  (((hasDerivAt_sin_half x).div_const 50).const_add 1).congr_deriv (by ring)

private theorem continuous_rate : Continuous rate := by unfold rate; fun_prop

private theorem continuous_weight : Continuous weight := by
  have := continuous_rate
  unfold weight
  fun_prop

private theorem half_add (x : ℝ) : (x + 4 * Real.pi) / 2 = x / 2 + 2 * Real.pi := by ring

private theorem periodic_rate : Periodic rate (4 * Real.pi) := fun x => by
  rw [rate, half_add, Real.sin_add_two_pi, rate]

private theorem periodic_weight : Periodic weight (4 * Real.pi) := fun x => by
  rw [weight, periodic_rate, half_add, Real.cos_add_two_pi, weight]

private theorem rate_mem (x : ℝ) : 49 / 50 ≤ rate x ∧ rate x ≤ 51 / 50 := by
  unfold rate
  constructor <;> linarith [Real.neg_one_le_sin (x / 2), Real.sin_le_one (x / 2)]

private theorem weight_pos (x : ℝ) : 0 < weight x := by
  have h1 := (rate_mem x).1
  have h2 := Real.neg_one_le_cos (x / 2)
  have h3 : rate x / 2 ≤ rate x - 2 * rate x ^ 2 + 2 * rate x ^ 3 := by
    nlinarith [mul_nonneg (by linarith : 0 ≤ rate x) (sq_nonneg (2 * rate x - 1))]
  unfold weight
  linarith

/-- The periodic solution `w` of `w' = (2τ² - 1) w - 1`. -/
private theorem exists_solution : ∃ w : ℝ → ℝ, Periodic w (4 * Real.pi) ∧ (∀ x, 0 < w x) ∧
    ∀ x, HasDerivAt w ((2 * rate x ^ 2 - 1) * w x - 1) x := by
  have hℓ : 0 < 4 * Real.pi := by positivity
  have hg : Continuous fun x => 1 - 2 * rate x ^ 2 := by
    have := continuous_rate
    fun_prop
  obtain ⟨Q, J, hper, h0, hQ⟩ := exists_periodic_solution hg
    (fun x => by simp only [periodic_rate x]) hℓ 1
  have hpos := periodic_solution_pos hg hQ hper hℓ (h0 ▸ one_pos)
  have hr : ∀ x, 0 < (2 * rate x ^ 2 - 1) * Q x := fun x =>
    mul_pos (by nlinarith [(rate_mem x).1]) (hpos x)
  have hJ : 0 < J := by
    by_contra! hJ
    have := periodic_deriv_eq_zero hℓ hQ hper (fun x => by linarith [hr x]) 0
    linarith [hr 0]
  refine ⟨fun x => Q x / J, fun x => by simp only [hper x], fun x => div_pos (hpos x) hJ,
    fun x => ?_⟩
  refine ((hQ x).div_const J).congr_deriv ?_
  field_simp
  ring

/-- The inequality `ψ' + (2τ² - 1) ψ ≤ μ` for the trigonometric polynomial `ψ`, in terms of
`S = sin (x/2)` and `C = cos (x/2)`. -/
private theorem test_le {S C : ℝ} (h : S ^ 2 + C ^ 2 = 1) :
    (C / 100 + (4 * -(S / 2) - 8 * (C / 2)) / 250
      + (3 / 5 * (S * C) - 19 / 5 * (C / 2 * C + S * -(S / 2))) / 2500)
      + (2 * (1 + S / 50) ^ 2 - 1) * (1 + S / 50 + (4 * C - 8 * S) / 250
        + (6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)) / 2500)
      ≤ C / 100 + (1 + S / 50) - 2 * (1 + S / 50) ^ 2 + 2 * (1 + S / 50) ^ 3 := by
  have hS : |S| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg C])
  have hC : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg S])
  have hS2 : |S ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hS
  have h1 : |4 * C - 8 * S| ≤ 12 := by
    rw [abs_le] at hS hC ⊢
    constructor <;> linarith [hS.1, hS.2, hC.1, hC.2]
  have h2 : |6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)| ≤ 28 / 5 := by
    have h3 : |S * C| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg S, abs_nonneg C]
    rw [abs_le] at hS2 h3 ⊢
    constructor <;> linarith [hS2.1, hS2.2, h3.1, h3.2]
  have h3 := abs_mul (S ^ 2) (4 * C - 8 * S) ▸
    mul_le_mul hS2 h1 (abs_nonneg _) zero_le_one
  have h4 := abs_mul S (6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)) ▸
    mul_le_mul hS h2 (abs_nonneg _) zero_le_one
  have h5 := abs_mul (S ^ 2) (6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)) ▸
    mul_le_mul hS2 h2 (abs_nonneg _) zero_le_one
  have h6 := neg_abs_le (S ^ 2 * (4 * C - 8 * S))
  have h7 := (le_abs_self (S ^ 2 * (4 * C - 8 * S))).trans h3
  have h8 := (le_abs_self (S * (6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)))).trans h4
  have h9 := (le_abs_self (S ^ 2 * (6 / 5 + 3 / 5 * S ^ 2 - 19 / 5 * (S * C)))).trans h5
  linear_combination h7 / 312500 + h8 / 31250 + h9 / 3125000 - 19 / 25000 * h

/-- The comparison of the two integrals, `∫ 1/w < ∫ w μ`. -/
private theorem integral_lt {w : ℝ → ℝ} (hper : Periodic w (4 * Real.pi)) (hw0 : ∀ x, 0 < w x)
    (hw : ∀ x, HasDerivAt w ((2 * rate x ^ 2 - 1) * w x - 1) x) :
    ∫ x in 0..4 * Real.pi, (w x)⁻¹ < ∫ x in 0..4 * Real.pi, w x * weight x := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hm := continuous_weight
  have hi : Continuous fun x => (w x)⁻¹ := hwc.inv₀ fun x => (hw0 x).ne'
  have h1 := integral_nonneg_of_add_deriv (g := fun x => w x * weight x - (w x)⁻¹ - 1 / 5000)
    (B := fun x => -(w x * (rate x + (4 * Real.cos (x / 2) - 8 * Real.sin (x / 2)) / 250
      + (6 / 5 + 3 / 5 * Real.sin (x / 2) ^ 2 - 19 / 5 * (Real.sin (x / 2) * Real.cos (x / 2)))
        / 2500) + Real.log (w x)
      + ((46 * Real.cos (x / 2) + 8 * Real.sin (x / 2)) / 250
        + (7 / 5 * (Real.sin (x / 2) * Real.cos (x / 2)) - 19 / 5 * Real.sin (x / 2) ^ 2) / 2500)))
    (by positivity : 0 ≤ 4 * Real.pi) (by fun_prop)
    (fun x _ => by
      have hs := hasDerivAt_sin_half x
      have hc := hasDerivAt_cos_half x
      exact ((((hw x).mul (((hasDerivAt_rate x).add
        (((hc.const_mul 4).sub (hs.const_mul 8)).div_const 250)).add
          (((((hs.pow 2).const_mul (3 / 5)).const_add (6 / 5)).sub
            ((hs.mul hc).const_mul (19 / 5))).div_const 2500))).add
          ((hw x).log (hw0 x).ne')).add
          ((((hc.const_mul 46).add (hs.const_mul 8)).div_const 250).add
            ((((hs.mul hc).const_mul (7 / 5)).sub
              ((hs.pow 2).const_mul (19 / 5))).div_const 2500))).neg)
    (fun x _ => by
      have h2 := hw0 x
      have h3 := Real.sin_sq_add_cos_sq (x / 2)
      have h4 := mul_nonneg h2.le (sub_nonneg.2 (test_le h3))
      have h5 : ((2 * rate x ^ 2 - 1) * w x - 1) / w x = 2 * rate x ^ 2 - 1 - (w x)⁻¹ := by
        field_simp
      refine h4.trans_eq ?_
      rw [h5]
      simp only [weight, rate, Nat.cast_ofNat, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
        Pi.pow_apply]
      linear_combination (7 / 25000) * h3)
    (by
      have e : 4 * Real.pi / 2 = 2 * Real.pi := by ring
      simp only [hper.eq, periodic_rate.eq, e, zero_div, Real.sin_two_pi, Real.cos_two_pi,
        Real.sin_zero, Real.cos_zero])
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
    smul_eq_mul] at h1
  linarith [Real.pi_pos]

/-- The amplitude `u = exp (cos (x/2)/25 + i (x - cos (x/2)/25))`. -/
private noncomputable def amplitude (x : ℝ) : ℂ :=
  exp ((Real.cos (x / 2) / 25 : ℝ) + (x - Real.cos (x / 2) / 25 : ℝ) * I)

private theorem hasDerivAt_exponent (x : ℝ) :
    HasDerivAt (fun x : ℝ => ((Real.cos (x / 2) / 25 : ℝ) : ℂ)
      + ((x - Real.cos (x / 2) / 25 : ℝ) : ℂ) * I) ((1 - rate x : ℝ) + (rate x : ℝ) * I) x := by
  have hc := (hasDerivAt_cos_half x).div_const 25
  refine (hc.ofReal_comp.add ((((hasDerivAt_id x).sub hc).ofReal_comp).mul_const I)).congr_deriv ?_
  simp only [rate]
  push_cast
  ring

private theorem hasDerivAt_amplitude (x : ℝ) :
    HasDerivAt amplitude (((1 - rate x : ℝ) + (rate x : ℝ) * I) * amplitude x) x :=
  (hasDerivAt_exponent x).cexp.congr_deriv (mul_comm _ _)

private theorem periodic_amplitude : Periodic amplitude (4 * Real.pi) := fun x => by
  have e : ((x + 4 * Real.pi - Real.cos (x / 2) / 25 : ℝ) : ℂ) * I
      = ((x - Real.cos (x / 2) / 25 : ℝ) : ℂ) * I + (2 : ℤ) * (2 * Real.pi * I) := by
    push_cast
    ring
  rw [amplitude, half_add, Real.cos_add_two_pi, e, ← add_assoc, exp_add, exp_int_mul_two_pi_mul_I,
    mul_one, amplitude]

private theorem periodWinding_amplitude : periodWinding (4 * Real.pi) amplitude = 2 := by
  have hr := continuous_rate
  have hc : Continuous fun x => ((1 - rate x : ℝ) : ℂ) + (rate x : ℝ) * I := by fun_prop
  have h := integral_logDeriv_eq hc hasDerivAt_amplitude periodic_amplitude fun _ => exp_ne_zero _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_exponent x)
    (hc.intervalIntegrable _ _)] at h
  have e : 4 * Real.pi / 2 = 2 * Real.pi := by ring
  rw [e, zero_div, Real.cos_two_pi, Real.cos_zero] at h
  have h2 : ((2 : ℤ) : ℂ) * (2 * Real.pi * I)
      = periodWinding (4 * Real.pi) amplitude * (2 * Real.pi * I) := by
    rw [← h]
    push_cast
    ring
  exact_mod_cast (mul_right_cancel₀ two_pi_I_ne_zero h2).symm

/-- The ratchet with the temperature `1/μ` and the force built from `w`. -/
private theorem isRatchetLandscape_of_solution {w : ℝ → ℝ}
    (hper : Periodic w (4 * Real.pi)) (hw0 : ∀ x, 0 < w x)
    (hw : ∀ x, HasDerivAt w ((2 * rate x ^ 2 - 1) * w x - 1) x) :
    IsRatchetLandscape (fun x => (2 * rate x ^ 2 - 1 - 2 / w x) / weight x)
      (fun x => (weight x)⁻¹) (4 * Real.pi) := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hr := continuous_rate
  have hm := continuous_weight
  exact
    { period_pos := by positivity
      continuous_force := ((by fun_prop : Continuous fun x => 2 * rate x ^ 2 - 1).sub
        (continuous_const.div hwc fun x => (hw0 x).ne')).div hm fun x => (weight_pos x).ne'
      continuous_temperature := hm.inv₀ fun x => (weight_pos x).ne'
      periodic_force := fun x => by simp only [periodic_rate x, periodic_weight x, hper x]
      periodic_temperature := fun x => by simp only [periodic_weight x]
      temperature_pos := fun x => inv_pos.2 (weight_pos x) }

/-- Its stationary density is `w μ / Z`, with the current `-1/Z`. -/
private theorem isStationaryRatchet_of_solution {w : ℝ → ℝ}
    (hper : Periodic w (4 * Real.pi)) (hw0 : ∀ x, 0 < w x)
    (hw : ∀ x, HasDerivAt w ((2 * rate x ^ 2 - 1) * w x - 1) x) (Z : ℝ) :
    IsStationaryRatchet (fun x => (2 * rate x ^ 2 - 1 - 2 / w x) / weight x)
      (fun x => (weight x)⁻¹) (4 * Real.pi)
      (fun x => w x * weight x / Z) (-Z⁻¹) :=
  { periodic := fun x => by simp only [periodic_weight x, hper x]
    current := fun x => by
      refine (((hw x).div_const Z).congr_of_eventuallyEq (.of_forall fun y => ?_)).congr_deriv ?_
      · have := (weight_pos y).ne'
        field_simp
      · have := (weight_pos x).ne'
        have := (hw0 x).ne'
        field_simp
        ring }

/-- The mode with the eigenvalue `-1 + i`. -/
private theorem isDiffusionMode_of_solution {w : ℝ → ℝ}
    (hper : Periodic w (4 * Real.pi)) (hw0 : ∀ x, 0 < w x)
    (hw : ∀ x, HasDerivAt w ((2 * rate x ^ 2 - 1) * w x - 1) x) {Z : ℝ}
    (hZ : 0 < Z) :
    IsDiffusionMode (fun x => (2 * rate x ^ 2 - 1 - 2 / w x) / weight x)
      (fun x => (weight x)⁻¹) (4 * Real.pi) (-1 + I)
      (fun x => amplitude x * (w x * weight x / Z : ℝ)) fun x => -(amplitude x
        * (1 + w x * ((1 - rate x : ℝ) + (rate x : ℝ) * I))) / Z :=
  { ne_zero := fun h => mul_ne_zero (exp_ne_zero _) (ofReal_ne_zero.2
      (div_pos (mul_pos (hw0 0) (weight_pos 0)) hZ).ne') (congrFun h 0)
    periodic := fun x => by simp only [periodic_amplitude x, periodic_weight x, hper x]
    current := fun x => by
      have hZ' : (Z : ℂ) ≠ 0 := ofReal_ne_zero.2 hZ.ne'
      have hm' : ∀ x, (weight x : ℂ) ≠ 0 := fun x => ofReal_ne_zero.2 (weight_pos x).ne'
      refine (((hasDerivAt_amplitude x).mul
        ((hw x).div_const Z).ofReal_comp).congr_of_eventuallyEq
          (.of_forall fun y => ?_)).congr_deriv ?_
      · have := hm' y
        simp only [Pi.mul_apply]
        push_cast
        field_simp
      · have := hm' x
        have : (w x : ℂ) ≠ 0 := ofReal_ne_zero.2 (hw0 x).ne'
        push_cast
        field_simp
        ring
    continuity := fun x => by
      have hζ : HasDerivAt (fun x => ((1 - rate x : ℝ) : ℂ) + (rate x : ℝ) * I)
          ((-(Real.cos (x / 2) / 100) : ℝ) + (Real.cos (x / 2) / 100 : ℝ) * I) x :=
        ((hasDerivAt_rate x).const_sub 1).ofReal_comp.add
          ((hasDerivAt_rate x).ofReal_comp.mul_const I)
      refine (((hasDerivAt_amplitude x).mul
        (((hw x).ofReal_comp.mul hζ).const_add 1)).neg.div_const (Z : ℂ)).congr_deriv ?_
      simp only [weight, Pi.mul_apply]
      push_cast
      linear_combination (-(amplitude x * w x * rate x ^ 2 / Z)) * I_sq }

/-- **The form with the frequency fails for modes that turn twice**: there is a diffusion on a
circle with a mode that turns twice, with `λ = -1 + i`, so `λ_R = λ_I`, and with an entropy
production smaller than `λ_I²/λ_R`. -/
theorem exists_entropyProduction_lt_of_two_turns :
    ∃ (f T P : ℝ → ℝ) (ℓ J : ℝ) (lam : ℂ) (q c : ℝ → ℂ), IsRatchetLandscape f T ℓ
      ∧ IsStationaryRatchet f T ℓ P J ∧ ∫ x in 0..ℓ, P x = 1 ∧ IsDiffusionMode f T ℓ lam q c
      ∧ lam = -1 + I ∧ modeWinding ℓ q = 2
      ∧ entropyProduction T P J ℓ < lam.im ^ 2 / -lam.re := by
  obtain ⟨w, hper, hw0, hw⟩ := exists_solution
  have hℓ : 0 < 4 * Real.pi := by positivity
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun x => (hw x).continuousAt
  have hr := continuous_rate
  have hm := continuous_weight
  have hlt := integral_lt hper hw0 hw
  set Z := ∫ x in 0..4 * Real.pi, w x * weight x with hZdef
  have hZ : 0 < Z := intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x => mul_pos (hw0 x) (weight_pos x)) hℓ
  have hland := isRatchetLandscape_of_solution hper hw0 hw
  have hstat := isStationaryRatchet_of_solution hper hw0 hw Z
  have hnorm : ∫ x in 0..4 * Real.pi, w x * weight x / Z = 1 := by
    rw [intervalIntegral.integral_div, ← hZdef, div_self hZ.ne']
  have hmode := isDiffusionMode_of_solution hper hw0 hw hZ
  refine ⟨_, _, _, _, _, _, _, _, hland, hstat, hnorm, hmode, rfl, ?_, ?_⟩
  · rw [modeWinding, ← periodWinding_div (hmode.continuous hland) hmode.periodic
      (hmode.apply_ne_zero hland (by simp)) (continuous_stationary hland hstat) hstat.periodic
      (hstat.pos hland hnorm), ← periodWinding_amplitude]
    congr 1
    funext x
    exact mul_div_cancel_right₀ _ (ofReal_ne_zero.2 (hstat.pos hland hnorm x).ne')
  · have h1 : ∀ x, ((weight x)⁻¹ * (w x * weight x / Z))⁻¹ = Z * (w x)⁻¹ := fun x => by
      have := (weight_pos x).ne'
      field_simp
    rw [entropyProduction_eq_mul]
    simp only [h1, add_re, neg_re, one_re, I_re, add_zero, neg_neg, add_im, neg_im, one_im,
      neg_zero, I_im, zero_add, one_pow, div_one]
    rw [intervalIntegral.integral_const_mul, neg_sq, ← mul_assoc, sq, mul_assoc Z⁻¹,
      inv_mul_cancel₀ hZ.ne', mul_one, inv_mul_lt_one₀ hZ]
    exact hlt

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.DiffusionOnCircle
