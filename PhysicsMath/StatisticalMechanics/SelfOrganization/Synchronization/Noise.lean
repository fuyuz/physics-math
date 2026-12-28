module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FokkerPlanck

/-!
# Noisy identical oscillators: order sets in at `K = 2D`

Identical oscillators with noise of strength `D`, in the limit of infinitely many of them and in
the frame that turns with them: a phase in the mean field of the order parameter `r` (mean phase
`0`) obeys the Fokker–Planck equation in the potential `V(θ) = -K r cos θ` with the diffusion
constant `D`. The stationary periodic densities are `∝ exp ((K r/D) cos θ)`, and one with `r > 0`
that is consistent with `r = ∫ cos θ p` exists exactly if `K > 2D`.

This is the mean-field XY model in thermal equilibrium: `p` is the canonical density at the
temperature `D` of a rotator in the field `K r`. It is order that arises spontaneously, but in
equilibrium.

## Physical assumptions
The Fokker–Planck equation with a mean field is the description of the system used here; that it
is the limit of finitely many noisy oscillators is **not** proven. Only stationary states are
treated, not their stability.

## Main definitions
- `IsNoisyStationaryState K D r p`, `vonMisesDensity`

## Main results
- `isNoisyStationaryState_iff`
- `exists_ordered_iff`: an ordered stationary state exists exactly for `K > 2D`

## References
- H. Sakaguchi, *Cooperative phenomena in coupled oscillator systems under external fields*,
  Prog. Theor. Phys. **79**, 39 (1988)
- S. H. Strogatz, *From Kuramoto to Crawford*, Physica D **143**, 1 (2000)
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.SelfOrganization

open BrownianMotion

variable {K D r κ : ℝ} {p : ℝ → ℝ}

/-- A **stationary state** of the noisy oscillators: a normalized periodic density whose
probability current in the potential `-K r cos θ` is the same everywhere, with the order
parameter `r`. -/
structure IsNoisyStationaryState (K D r : ℝ) (p : ℝ → ℝ) : Prop where
  /-- The density is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 p
  /-- It is a function on the circle. -/
  periodic : Function.Periodic p (2 * π)
  /-- It is normalized. -/
  normalized : ∫ θ in -π..π, p θ = 1
  /-- The Fokker–Planck equation: the current has no divergence. -/
  stationary : ∀ θ, deriv (probabilityCurrent 1 D (fun x => -(K * r * cos x)) p) θ = 0
  /-- The order parameter is produced by the oscillators themselves. -/
  selfConsistent : ∫ θ in -π..π, cos θ * p θ = r

/-- `Z(κ) = ∫ e^{κ cos θ}`. -/
noncomputable def vonMisesNorm (κ : ℝ) : ℝ := ∫ θ in -π..π, exp (κ * cos θ)

/-- The density `e^{κ cos θ} / Z(κ)`. -/
noncomputable def vonMisesDensity (κ θ : ℝ) : ℝ := exp (κ * cos θ) / vonMisesNorm κ

/-- `q(κ) = ∫ sin² θ e^{κ cos θ} / Z(κ)`; the mean of `cos θ` is `κ q(κ)`. -/
noncomputable def sineSquareMean (κ : ℝ) : ℝ :=
  (∫ θ in -π..π, sin θ ^ 2 * exp (κ * cos θ)) / vonMisesNorm κ

theorem vonMisesNorm_pos (κ : ℝ) : 0 < vonMisesNorm κ :=
  intervalIntegral.intervalIntegral_pos_of_pos
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun _ => exp_pos _) (by linarith [pi_pos])

/-- Integration by parts: `∫ cos θ e^{κ cos θ} = κ ∫ sin² θ e^{κ cos θ}`. -/
theorem integral_cos_mul_vonMisesDensity (κ : ℝ) :
    ∫ θ in -π..π, cos θ * vonMisesDensity κ θ = κ * sineSquareMean κ := by
  have hd : ∀ θ, HasDerivAt (fun θ => sin θ * exp (κ * cos θ))
      (cos θ * exp (κ * cos θ) - κ * (sin θ ^ 2 * exp (κ * cos θ))) θ := fun θ => by
    refine ((hasDerivAt_sin θ).mul ((hasDerivAt_cos θ).const_mul κ).exp).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    sin_neg, sin_pi, neg_zero, zero_mul, zero_mul, sub_zero, sub_eq_zero] at h
  simp only [vonMisesDensity, sineSquareMean, mul_div_assoc']
  rw [intervalIntegral.integral_div, h]

private theorem isNoisyStationaryState_density (hD : D ≠ 0) (κ : ℝ) :
    ContDiff ℝ 2 (vonMisesDensity κ) ∧ Function.Periodic (vonMisesDensity κ) (2 * π)
      ∧ (∫ θ in -π..π, vonMisesDensity κ θ = 1)
      ∧ (κ = K * r / D → ∀ θ, deriv (probabilityCurrent 1 D (fun x => -(K * r * cos x))
        (vonMisesDensity κ)) θ = 0) := by
  refine ⟨?_, fun θ => ?_, ?_, fun hκ θ => ?_⟩
  · unfold vonMisesDensity
    exact (contDiff_exp.comp (contDiff_const.mul contDiff_cos)).div_const _
  · simp only [vonMisesDensity, cos_add_two_pi]
  · simp only [vonMisesDensity, intervalIntegral.integral_div]
    exact div_self (vonMisesNorm_pos κ).ne'
  have h : probabilityCurrent 1 D (fun x => -(K * r * cos x)) (vonMisesDensity κ)
      = fun _ => 0 := funext fun x => by
    have h1 : HasDerivAt (fun x => -(K * r * cos x)) (-(K * r * -sin x)) x :=
      ((hasDerivAt_cos x).const_mul (K * r)).neg
    have h2 : HasDerivAt (vonMisesDensity κ)
        (exp (κ * cos x) * (κ * -sin x) / vonMisesNorm κ) x :=
      (((hasDerivAt_cos x).const_mul κ).exp).div_const _
    rw [probabilityCurrent, h1.deriv, h2.deriv, vonMisesDensity, hκ]
    field_simp
    ring
  rw [h, deriv_const]

/-- **The stationary states** are the densities `∝ e^{(K r/D) cos θ}` whose order parameter
is `r`. -/
theorem isNoisyStationaryState_iff (hD : D ≠ 0) :
    IsNoisyStationaryState K D r p ↔
      p = vonMisesDensity (K * r / D) ∧ r = (K * r / D) * sineSquareMean (K * r / D) := by
  set κ := K * r / D with hκ
  obtain ⟨h1, h2, h3, h4⟩ := isNoisyStationaryState_density (K := K) (r := r) hD κ
  constructor
  · intro h
    set V : ℝ → ℝ := fun x => -(K * r * cos x) with hV
    have hVd : ContDiff ℝ 2 V := (contDiff_const.mul contDiff_cos).neg
    have hVd1 : Differentiable ℝ V := hVd.differentiable two_ne_zero
    have hpd : Differentiable ℝ p := h.contDiff.differentiable two_ne_zero
    set J := probabilityCurrent 1 D V p with hJ
    have hJd : Differentiable ℝ J := by
      have hV' : Differentiable ℝ (deriv V) := hVd.differentiable_deriv_two
      have hp' : Differentiable ℝ (deriv p) := h.contDiff.differentiable_deriv_two
      rw [hJ]
      unfold probabilityCurrent
      exact (((hpd.mul hV').div_const _).add (hp'.const_mul _)).neg
    have hJc : ∀ x, J x = J 0 := fun x => is_const_of_deriv_eq_zero hJd h.stationary x 0
    -- the current vanishes: it is the derivative of a periodic function divided by a weight
    have hF : ∀ x, HasDerivAt (fun x => p x * exp (V x / D))
        (-(J 0) / D * exp (V x / D)) x := fun x => by
      have h' := (hpd x).hasDerivAt.mul ((hVd1 x).hasDerivAt.div_const D).exp
      refine h'.congr_deriv ?_
      have hJx : J 0 = -(p x * deriv V x / 1 + D * deriv p x) := (hJc x).symm
      rw [hJx]
      field_simp
      ring
    have hw : Continuous fun x => exp (V x / D) := (hVd1.continuous.div_const _).rexp
    have h0 : J 0 = 0 := by
      have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π)
        (fun x _ => hF x) ((continuous_const.mul hw).intervalIntegrable _ _)
      have hp : p π = p (-π) := by
        have := h.periodic (-π)
        rwa [show -π + 2 * π = π by ring] at this
      have hVp : V π = V (-π) := by simp [hV]
      rw [intervalIntegral.integral_const_mul, hp, hVp, sub_self] at hi
      have hpos : 0 < ∫ x in -π..π, exp (V x / D) :=
        intervalIntegral.intervalIntegral_pos_of_pos (hw.intervalIntegrable _ _)
          (fun _ => exp_pos _) (by linarith [pi_pos])
      have := (mul_eq_zero.mp hi).resolve_right hpos.ne'
      exact neg_eq_zero.mp ((div_eq_zero_iff.mp this).resolve_right hD)
    have hzero : ∀ x, probabilityCurrent 1 (D / 1) V p x = 0 := fun x => by
      rw [div_one, ← hJ, hJc, h0]
    have hp := eq_canonical_of_probabilityCurrent_eq_zero one_ne_zero hD hVd1 hpd hzero
    have hform : ∀ x, p x = p 0 * exp (V 0 / D) * vonMisesNorm κ * vonMisesDensity κ x := by
      intro x
      rw [hp x, vonMisesDensity, mul_assoc (p 0 * exp (V 0 / D)),
        mul_div_cancel₀ _ (vonMisesNorm_pos κ).ne']
      congr 2
      rw [hκ, hV]
      ring
    have hc : p 0 * exp (V 0 / D) * vonMisesNorm κ = 1 := by
      have h5 := h.normalized
      rwa [intervalIntegral.integral_congr
        (g := fun x => p 0 * exp (V 0 / D) * vonMisesNorm κ * vonMisesDensity κ x)
        fun x _ => hform x, intervalIntegral.integral_const_mul, h3, mul_one] at h5
    have hpv : p = vonMisesDensity κ := funext fun x => by rw [hform, hc, one_mul]
    refine ⟨hpv, ?_⟩
    rw [← integral_cos_mul_vonMisesDensity, ← hpv, h.selfConsistent]
  · rintro ⟨rfl, h⟩
    exact ⟨h1, h2, h3, h4 rfl, by rw [integral_cos_mul_vonMisesDensity, ← h]⟩

theorem continuous_sineSquareMean : Continuous sineSquareMean := by
  have h : ∀ f : ℝ → ℝ, Continuous f →
      Continuous fun κ => ∫ θ in -π..π, f θ * exp (κ * cos θ) := fun f hf =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun κ θ => f θ * exp (κ * cos θ)) (by
        simp only [Function.uncurry_def]
        fun_prop) _ _
  refine (h _ (continuous_sin.pow 2)).div ?_ fun κ => (vonMisesNorm_pos κ).ne'
  have h1 := h (fun _ => 1) continuous_const
  simp only [one_mul] at h1
  exact h1

theorem sineSquareMean_zero : sineSquareMean 0 = 1 / 2 := by
  have h1 : ∫ θ in -π..π, sin θ ^ 2 = π := by
    rw [integral_sin_sq, sin_neg, sin_pi]
    ring
  have h2 : vonMisesNorm 0 = 2 * π := by
    simp only [vonMisesNorm, zero_mul, exp_zero, intervalIntegral.integral_const, smul_eq_mul]
    ring
  simp only [sineSquareMean, zero_mul, exp_zero, mul_one, h1, h2]
  field_simp

private theorem vonMisesNorm_eq (κ : ℝ) :
    ∫ θ in -π..π, sin θ ^ 2 * exp (κ * cos θ) ≤ vonMisesNorm κ :=
  intervalIntegral.integral_mono_on (by linarith [pi_pos])
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ =>
    mul_le_of_le_one_left (exp_pos _).le (sin_sq_le_one θ)

/-- For `κ > 0` one has `q(κ) ≤ 1/κ`, since the mean of `cos θ` is at most `1`. -/
theorem sineSquareMean_le_inv (hκ : 0 < κ) : sineSquareMean κ ≤ 1 / κ := by
  have h : ∫ θ in -π..π, cos θ * vonMisesDensity κ θ ≤ ∫ θ in -π..π, vonMisesDensity κ θ := by
    have hc : Continuous (vonMisesDensity κ) := by
      unfold vonMisesDensity
      fun_prop
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      ((continuous_cos.mul hc).intervalIntegrable _ _) (hc.intervalIntegrable _ _) fun θ _ => ?_
    exact mul_le_of_le_one_left (div_nonneg (exp_pos _).le (vonMisesNorm_pos κ).le) (cos_le_one θ)
  have h1 : ∫ θ in -π..π, vonMisesDensity κ θ = 1 := by
    simp only [vonMisesDensity, intervalIntegral.integral_div]
    exact div_self (vonMisesNorm_pos κ).ne'
  rw [integral_cos_mul_vonMisesDensity, h1] at h
  rwa [le_div_iff₀ hκ, mul_comm]

private theorem integral_neg_pi_pi_split {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ θ in -π..π, f θ = ∫ θ in (0 : ℝ)..π / 2, (f θ + f (-θ) + f (π - θ) + f (θ - π)) := by
  have hi : ∀ a b, IntervalIntegrable f volume a b := fun a b => hf.intervalIntegrable a b
  have h1 : ∫ θ in (0 : ℝ)..π / 2, f (-θ) = ∫ θ in -(π / 2)..0, f θ := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have h2 : ∫ θ in (0 : ℝ)..π / 2, f (π - θ) = ∫ θ in π / 2..π, f θ := by
    rw [intervalIntegral.integral_comp_sub_left, sub_zero]
    congr 1
    ring
  have h3 : ∫ θ in (0 : ℝ)..π / 2, f (θ - π) = ∫ θ in -π..-(π / 2), f θ := by
    rw [intervalIntegral.integral_comp_sub_right, zero_sub]
    congr 1
    ring
  have c1 : Continuous fun θ => f (-θ) := hf.comp continuous_neg
  have c2 : Continuous fun θ => f (π - θ) := hf.comp (continuous_const.sub continuous_id)
  have c3 : Continuous fun θ => f (θ - π) := hf.comp (continuous_id.sub continuous_const)
  have c4 : Continuous fun θ => f θ + f (-θ) := hf.add c1
  have c5 : Continuous fun θ => f θ + f (-θ) + f (π - θ) := c4.add c2
  rw [intervalIntegral.integral_add (c5.intervalIntegrable _ _) (c3.intervalIntegrable _ _),
    intervalIntegral.integral_add (c4.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
    intervalIntegral.integral_add (hi _ _) (c1.intervalIntegrable _ _), h1, h2, h3,
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-π) (-(π / 2))) (hi (-(π / 2)) π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (-(π / 2)) 0) (hi 0 π),
    ← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  ring

/-- For `κ ≠ 0` one has `q(κ) < 1/2`: the mean of `cos 2θ` is positive. -/
theorem sineSquareMean_lt_half (hκ : κ ≠ 0) : sineSquareMean κ < 1 / 2 := by
  -- `∫ cos 2θ e^{κ cos θ} = κ ∫ sin² θ cos θ e^{κ cos θ}`
  have hd : ∀ θ, HasDerivAt (fun θ => sin θ * cos θ * exp (κ * cos θ))
      ((1 - 2 * sin θ ^ 2) * exp (κ * cos θ) - κ * (sin θ ^ 2 * cos θ * exp (κ * cos θ))) θ :=
    fun θ => by
      refine (((hasDerivAt_sin θ).mul (hasDerivAt_cos θ)).mul
        ((hasDerivAt_cos θ).const_mul κ).exp).congr_deriv ?_
      simp only [Pi.mul_apply]
      linear_combination exp (κ * cos θ) * sin_sq_add_cos_sq θ
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun θ _ => hd θ)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    sin_neg, sin_pi, neg_zero, zero_mul, zero_mul, zero_mul, zero_mul, sub_zero, sub_eq_zero] at h
  -- the right-hand side is positive
  have hpos : 0 < κ * ∫ θ in -π..π, sin θ ^ 2 * cos θ * exp (κ * cos θ) := by
    rw [integral_neg_pi_pi_split (by fun_prop), ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun θ hθ => ?_) (by positivity)
    have hs : 0 < sin θ := sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, pi_pos])
    have hc : 0 < cos θ := cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
    have h1 : cos (θ - π) = -cos θ := cos_sub_pi θ
    have h2 : sin (θ - π) = -sin θ := sin_sub_pi θ
    simp only [sin_neg, cos_neg, sin_pi_sub, cos_pi_sub, h1, h2, neg_sq, mul_neg, neg_mul]
    have h3 : 0 < κ * (exp (κ * cos θ) - exp (-(κ * cos θ))) := by
      rcases lt_or_gt_of_ne hκ with hk | hk
      · have : κ * cos θ < 0 := mul_neg_of_neg_of_pos hk hc
        exact mul_pos_of_neg_of_neg hk (sub_neg.mpr (exp_lt_exp.mpr (by linarith)))
      · have : 0 < κ * cos θ := mul_pos hk hc
        exact mul_pos hk (sub_pos.mpr (exp_lt_exp.mpr (by linarith)))
    have := mul_pos (mul_pos (sq_pos_of_pos hs) hc) h3
    refine lt_of_lt_of_eq (mul_pos two_pos this) ?_
    ring
  have h4 : ∫ θ in -π..π, (1 - 2 * sin θ ^ 2) * exp (κ * cos θ)
      = vonMisesNorm κ - 2 * ∫ θ in -π..π, sin θ ^ 2 * exp (κ * cos θ) := by
    rw [vonMisesNorm, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    exact intervalIntegral.integral_congr fun θ _ => by ring
  rw [← h, h4] at hpos
  rw [sineSquareMean, div_lt_iff₀ (vonMisesNorm_pos κ)]
  linarith

/-- **Order sets in at `K = 2D`**: a stationary state with `r > 0` exists exactly if `K > 2D`. -/
theorem exists_ordered_iff (hD : 0 < D) :
    (∃ r p, 0 < r ∧ IsNoisyStationaryState K D r p) ↔ 2 * D < K := by
  constructor
  · rintro ⟨r, p, hr, h⟩
    have h1 := ((isNoisyStationaryState_iff hD.ne').mp h).2
    set κ := K * r / D with hκ
    have hq : 0 ≤ sineSquareMean κ := div_nonneg (intervalIntegral.integral_nonneg
      (by linarith [pi_pos]) fun θ _ => mul_nonneg (sq_nonneg _) (exp_pos _).le)
      (vonMisesNorm_pos κ).le
    have h2 : D = K * sineSquareMean κ := by
      have h3 : r * D = r * (K * sineSquareMean κ) := by
        conv_lhs => rw [h1]
        rw [hκ]
        field_simp
      exact mul_left_cancel₀ hr.ne' h3
    have hK : 0 < K := pos_of_mul_pos_left (h2 ▸ hD) hq
    have hκ0 : κ ≠ 0 := (div_pos (mul_pos hK hr) hD).ne'
    have := mul_lt_mul_of_pos_left (sineSquareMean_lt_half hκ0) hK
    linarith
  · intro hK
    have hK0 : 0 < K := by linarith
    set x : ℝ := 2 * K / D with hx
    have hx0 : 0 < x := by positivity
    have h1 : sineSquareMean x < D / K := by
      refine (sineSquareMean_le_inv hx0).trans_lt ?_
      rw [hx, one_div_div, div_lt_div_iff₀ (by positivity) hK0]
      nlinarith
    have h2 : D / K < sineSquareMean 0 := by
      rw [sineSquareMean_zero, div_lt_div_iff₀ hK0 two_pos]
      linarith
    obtain ⟨κ, hκ, hq⟩ := intermediate_value_Icc' hx0.le continuous_sineSquareMean.continuousOn
      ⟨h1.le, h2.le⟩
    have hκ0 : 0 < κ := lt_of_le_of_ne hκ.1 fun h => h2.ne' (h ▸ hq)
    set r := κ * D / K with hr
    have hκr : K * r / D = κ := by
      rw [hr]
      field_simp
    refine ⟨r, vonMisesDensity κ, by positivity, (isNoisyStationaryState_iff hD.ne').mpr ?_⟩
    rw [hκr, hq]
    exact ⟨rfl, by rw [hr, mul_div_assoc]⟩

end PhysicsMath.StatisticalMechanics.SelfOrganization
