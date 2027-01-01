module

public import PhysicsMath.Mathematics.LayerInequalities
public import PhysicsMath.Mathematics.IsotropicCurve

/-!
# Two orthogonal functions on a circle

Let `k > 0` and `P ≥ 0` be continuous on `[0, ℓ]`, with `∫ P = 1`, and let `X` and `Y` be real
functions with the period `ℓ` whose means with the weight `P` are zero and that are orthogonal to
each other. Then the sum of the two Rayleigh quotients of the operator `-(u'/k)'/P` satisfies

  **`(∫ X'²/k / ∫ P X² + ∫ Y'²/k / ∫ P Y²) · ∫ k ≥ 54`**.

This is the continuous form of `IsotropicRayleigh.lean`. The derivatives are written as `X' = k ξ`,
`Y' = k η`. Pure mathematics; no physical assumption is used.

## Main results
- `fiftyFour_le_rayleigh_add_mul_integral`: **the bound for two Rayleigh quotients**
-/

@[expose] public section

open Complex MeasureTheory

namespace PhysicsMath.Mathematics

variable {ℓ : ℝ} {X Y ξ η P k : ℝ → ℝ}

/-- **The bound for two Rayleigh quotients**: if `X` and `Y` have the mean zero and are orthogonal
to each other with respect to the density `P`, and `X' = k ξ`, `Y' = k η`, then
`54 ≤ (∫ k ξ² / ∫ P X² + ∫ k η² / ∫ P Y²) · ∫ k`. -/
theorem fiftyFour_le_rayleigh_add_mul_integral (hℓ : 0 ≤ ℓ) (hk : Continuous k)
    (hk0 : ∀ x, 0 < k x) (hP : Continuous P) (hP0 : ∀ x, 0 ≤ P x) (hP1 : ∫ x in 0..ℓ, P x = 1)
    (hX' : ∀ x, HasDerivAt X (k x * ξ x) x) (hY' : ∀ x, HasDerivAt Y (k x * η x) x)
    (hξ : Continuous ξ) (hη : Continuous η) (hXc : X ℓ = X 0) (hYc : Y ℓ = Y 0)
    (hX : ∫ x in 0..ℓ, P x * X x = 0) (hY : ∫ x in 0..ℓ, P x * Y x = 0)
    (hXY : ∫ x in 0..ℓ, P x * (X x * Y x) = 0) (hXX : 0 < ∫ x in 0..ℓ, P x * X x ^ 2)
    (hYY : 0 < ∫ x in 0..ℓ, P x * Y x ^ 2) :
    54 ≤ ((∫ x in 0..ℓ, k x * ξ x ^ 2) / (∫ x in 0..ℓ, P x * X x ^ 2)
      + (∫ x in 0..ℓ, k x * η x ^ 2) / ∫ x in 0..ℓ, P x * Y x ^ 2) * ∫ x in 0..ℓ, k x := by
  have hXcont : Continuous X := continuous_iff_continuousAt.2 fun x => (hX' x).continuousAt
  have hYcont : Continuous Y := continuous_iff_continuousAt.2 fun x => (hY' x).continuousAt
  set A := ∫ x in 0..ℓ, P x * X x ^ 2 with hA
  set B := ∫ x in 0..ℓ, P x * Y x ^ 2 with hB
  set a := (√(2 * A))⁻¹ with ha
  set b := (√(2 * B))⁻¹ with hb
  have ha2 : a ^ 2 * A = 1 / 2 := by
    rw [ha, inv_pow, Real.sq_sqrt (by linarith)]
    field_simp
  have hb2 : b ^ 2 * B = 1 / 2 := by
    rw [hb, inv_pow, Real.sq_sqrt (by linarith)]
    field_simp
  -- the closed curve with the coordinates `a X` and `b Y`
  set w : ℝ → ℂ := fun x => (a * X x : ℝ) + (b * Y x : ℝ) * I with hw
  set z : ℝ → ℂ := fun x => (a * ξ x : ℝ) + (b * η x : ℝ) * I with hz
  have hzc : Continuous z := by fun_prop
  have hwd : ∀ x, HasDerivAt w (k x * z x) x := fun x => by
    refine ((((hX' x).const_mul a).ofReal_comp).add
      ((((hY' x).const_mul b).ofReal_comp).mul_const I)).congr_deriv ?_
    simp only [hz]
    push_cast
    ring
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 ℓ := fun hf =>
    hf.intervalIntegrable _ _
  have hc : ∀ f g : ℝ → ℝ, Continuous f → Continuous g →
      ∫ x in 0..ℓ, ((f x : ℂ) + g x * I) = (∫ x in 0..ℓ, f x : ℝ) + (∫ x in 0..ℓ, g x : ℝ) * I :=
    fun f g hf hg => by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_mul_const,
        intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal]
  have h1 : ∫ x in 0..ℓ, P x * w x = 0 := by
    have e : ∀ x, (P x : ℂ) * w x = (a * (P x * X x) : ℝ) + (b * (P x * Y x) : ℝ) * I := fun x => by
      simp only [hw]
      push_cast
      ring
    simp only [e]
    rw [hc _ _ (by fun_prop) (by fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hX, hY]
    simp
  have h2 : ∫ x in 0..ℓ, P x * w x ^ 2 = 0 := by
    have e : ∀ x, (P x : ℂ) * w x ^ 2 = (a ^ 2 * (P x * X x ^ 2) - b ^ 2 * (P x * Y x ^ 2) : ℝ)
        + (2 * a * b * (P x * (X x * Y x)) : ℝ) * I := fun x => by
      simp only [hw]
      push_cast
      linear_combination (P x * (b * Y x) ^ 2 : ℂ) * I_sq
    simp only [e]
    rw [hc _ _ (by fun_prop) (by fun_prop), intervalIntegral.integral_sub (hi (by fun_prop))
      (hi (by fun_prop)), intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← hA, ← hB, ha2, hb2, hXY]
    simp
  have h3 : ∫ x in 0..ℓ, P x * normSq (w x) = 1 := by
    have e : ∀ x, P x * normSq (w x) = a ^ 2 * (P x * X x ^ 2) + b ^ 2 * (P x * Y x ^ 2) :=
      fun x => by
        simp only [hw, normSq_add_mul_I]
        ring
    simp only [e]
    rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hA, ← hB, ha2,
      hb2, add_halves]
  have hL := three_sqrt_three_le_integral_norm hwd (by fun_prop) hℓ
    (by simp only [hw, hXc, hYc]) hP hP0 hP1 h1 h2 h3
  simp only [norm_mul, norm_real, Real.norm_of_nonneg (hk0 _).le] at hL
  -- the inequality of Cauchy and Schwarz with the weight `k`
  have hCS := sq_intervalIntegral_mul_le (g := fun x => ‖z x‖) hk hzc.norm (fun x => (hk0 x).le)
    hℓ
  have e : ∫ x in 0..ℓ, k x * ‖z x‖ ^ 2
      = ((∫ x in 0..ℓ, k x * ξ x ^ 2) / A + (∫ x in 0..ℓ, k x * η x ^ 2) / B) / 2 := by
    have h5 : ∀ x, k x * ‖z x‖ ^ 2 = a ^ 2 * (k x * ξ x ^ 2) + b ^ 2 * (k x * η x ^ 2) :=
      fun x => by
        rw [← normSq_eq_norm_sq]
        simp only [hz, normSq_add_mul_I]
        ring
    simp only [h5]
    rw [intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      show a ^ 2 = 1 / 2 / A from eq_div_of_mul_eq hXX.ne' ha2,
      show b ^ 2 = 1 / 2 / B from eq_div_of_mul_eq hYY.ne' hb2]
    ring
  rw [e] at hCS
  have h27 : 27 ≤ (∫ x in 0..ℓ, k x * ‖z x‖) ^ 2 := by
    refine le_of_eq_of_le ?_ (pow_le_pow_left₀ (by positivity) hL 2)
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  linear_combination 2 * h27 + 2 * hCS

end PhysicsMath.Mathematics
