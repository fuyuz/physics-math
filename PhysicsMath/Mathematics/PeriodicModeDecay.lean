module

public import PhysicsMath.Mathematics.PeriodicRayleigh
public import PhysicsMath.Mathematics.TurningMode

/-!
# The decay of a periodic solution of `u'' + s u' = λ m u`

Let `u` and `v` be a periodic solution of `u' = k v`, `v' = -s k v + λ M u` with the period `ℓ` and
an exponent `λ` that is not real (`TurningMode.lean`). Then

  **`27 ≤ -Re λ · ∫ k`** if `∫ M = 1`,

for every real number `s` and every number of turns of `u`. In the two quadratic forms `∫ M |u|²`
and `∫ M u²` the term with `s` is the integral of a derivative and vanishes. So in the plane of
`u` there are two orthogonal axes such that both coordinates have the Rayleigh quotient `-Re λ`,
and the theorem for two orthogonal functions (`PeriodicRayleigh.lean`) gives the bound. Pure
mathematics; no physical assumption is used.

## Main results
- `IsPeriodicMode.integral_sq_eq`, `IsPeriodicMode.integral_normSq_eq`: the two quadratic forms
- `IsPeriodicMode.twentySeven_le`: **the bound for the decay**
-/

@[expose] public section

open Complex Function MeasureTheory

namespace PhysicsMath.Mathematics.IsPeriodicMode

variable {ℓ s : ℝ} {k M : ℝ → ℝ} {lam : ℂ} {u v : ℝ → ℂ}

private theorem integral_deriv_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f f' : ℝ → E} (hf : ∀ x, HasDerivAt f (f' x) x) (hf' : Continuous f')
    (hp : Periodic f ℓ) : ∫ x in 0..ℓ, f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hf x)
    (hf'.intervalIntegrable _ _), hp.eq, sub_self]

/-- The mean of a mode with a nonzero exponent is zero. -/
theorem integral_eq_zero (h : IsPeriodicMode ℓ s k M lam u v) (hlam : lam ≠ 0) :
    ∫ x in 0..ℓ, M x * u x = 0 := by
  have hk := h.continuous_speed
  have hM := h.continuous_weight
  have hu := h.continuous_u
  have hv := h.continuous_v
  have h1 := integral_deriv_eq_zero (ℓ := ℓ) (f := fun x => v x + s * u x)
    (f' := fun x => lam * (M x * u x))
    (fun x => ((h.hasDerivAt_v x).add ((h.hasDerivAt_u x).const_mul (s : ℂ))).congr_deriv (by ring))
    (by fun_prop) fun x => by simp only [h.periodic x, h.periodic_velocity x]
  rw [intervalIntegral.integral_const_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left hlam

/-- `λ ∫ M u² = -∫ k v²`: the term with `s` does not contribute. -/
theorem integral_sq_eq (h : IsPeriodicMode ℓ s k M lam u v) :
    lam * ∫ x in 0..ℓ, M x * u x ^ 2 = -∫ x in 0..ℓ, k x * v x ^ 2 := by
  have hk := h.continuous_speed
  have hM := h.continuous_weight
  have hu := h.continuous_u
  have hv := h.continuous_v
  have h1 := integral_deriv_eq_zero (ℓ := ℓ) (f := fun x => u x * v x + s / 2 * u x ^ 2)
    (f' := fun x => lam * (M x * u x ^ 2) + k x * v x ^ 2)
    (fun x => (((h.hasDerivAt_u x).mul (h.hasDerivAt_v x)).add
      (((h.hasDerivAt_u x).pow 2).const_mul (s / 2 : ℂ))).congr_deriv (by
        push_cast
        ring)) (by fun_prop) fun x => by simp only [h.periodic x, h.periodic_velocity x]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- `Re λ ∫ M |u|² = -∫ k |v|²`: the term with `s` does not contribute. -/
theorem integral_normSq_eq (h : IsPeriodicMode ℓ s k M lam u v) :
    lam.re * ∫ x in 0..ℓ, M x * normSq (u x) = -∫ x in 0..ℓ, k x * normSq (v x) := by
  have hk := h.continuous_speed
  have hM := h.continuous_weight
  have hu := h.continuous_u
  have hv := h.continuous_v
  have hre : ∀ {z : ℝ → ℂ} {z' : ℂ} {x : ℝ}, HasDerivAt z z' x →
      HasDerivAt (fun y => (z y).re) z'.re x := fun h => reCLM.hasFDerivAt.comp_hasDerivAt _ h
  have him : ∀ {z : ℝ → ℂ} {z' : ℂ} {x : ℝ}, HasDerivAt z z' x →
      HasDerivAt (fun y => (z y).im) z'.im x := fun h => imCLM.hasFDerivAt.comp_hasDerivAt _ h
  have h1 := integral_deriv_eq_zero (ℓ := ℓ)
    (f := fun x => (u x).re * (v x).re + (u x).im * (v x).im
      + s * (((u x).re ^ 2 + (u x).im ^ 2) / 2))
    (f' := fun x => lam.re * (M x * normSq (u x)) + k x * normSq (v x)) (fun x => by
      have h1 := hre (h.hasDerivAt_u x)
      have h2 := him (h.hasDerivAt_u x)
      refine (((h1.mul (hre (h.hasDerivAt_v x))).add (h2.mul (him (h.hasDerivAt_v x)))).add
        ((((h1.pow 2).add (h2.pow 2)).div_const 2).const_mul s)).congr_deriv ?_
      simp only [normSq_apply, add_re, neg_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
        add_im, neg_im, mul_im, add_zero, Nat.cast_ofNat]
      ring) (by fun_prop) fun x => by simp only [h.periodic x, h.periodic_velocity x]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul] at h1
  exact eq_neg_of_add_eq_zero_left h1

private theorem re_integral_mul_sq {m : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ} (hm : Continuous m)
    (hf : Continuous f) : (∫ x in a..b, m x * f x ^ 2).re
      = (∫ x in a..b, m x * (f x).re ^ 2) - ∫ x in a..b, m x * (f x).im ^ 2 := by
  rw [← reCLM_apply, ← reCLM.intervalIntegral_comp_comm
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    ← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  funext x
  rw [reCLM_apply, re_ofReal_mul, pow_two, mul_re]
  ring

private theorem integral_mul_normSq {m : ℝ → ℝ} {f : ℝ → ℂ} {a b : ℝ} (hm : Continuous m)
    (hf : Continuous f) : ∫ x in a..b, m x * normSq (f x)
      = (∫ x in a..b, m x * (f x).re ^ 2) + ∫ x in a..b, m x * (f x).im ^ 2 := by
  rw [← intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  congr 1
  funext x
  rw [normSq_apply]
  ring

/-- **A mode with an exponent that is not real does not lie on a line** through the origin. -/
theorem not_forall_im_mul_eq_zero (h : IsPeriodicMode ℓ s k M lam u v) (him : lam.im ≠ 0)
    {ω : ℂ} (hω : ω ≠ 0) : ¬∀ x, (ω * u x).im = 0 := by
  intro hu0
  have hv0 : ∀ x, (ω * v x).im = 0 := fun x => by
    have h1 := ((imCLM.hasFDerivAt.comp_hasDerivAt x ((h.hasDerivAt_u x).const_mul ω))).unique
      ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (.of_forall hu0))
    rw [imCLM_apply, mul_left_comm, im_ofReal_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (h.speed_pos x).ne'
  refine h.ne_zero (funext fun x => ?_)
  have h1 := ((imCLM.hasFDerivAt.comp_hasDerivAt x ((h.hasDerivAt_v x).const_mul ω))).unique
    ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq (.of_forall hv0))
  have h2 : ω * (-(s * (k x * v x)) + lam * (M x * u x))
      = ((-(s * k x) : ℝ) : ℂ) * (ω * v x) + M x * (lam * (ω * u x)) := by
    push_cast
    ring
  rw [h2, imCLM_apply, add_im, im_ofReal_mul, im_ofReal_mul, hv0, mul_zero, zero_add, mul_im lam,
    hu0, mul_zero, zero_add] at h1
  have h3 := (mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left (h.weight_pos x).ne')).resolve_left
    him
  exact (mul_eq_zero.1 (Complex.ext h3 (hu0 x) : ω * u x = 0)).resolve_left hω

/-- The imaginary part of an oscillating mode, times any `ω ≠ 0`, has a positive second moment. -/
theorem integral_mul_sq_im_pos (h : IsPeriodicMode ℓ s k M lam u v) (him : lam.im ≠ 0) {ω : ℂ}
    (hω : ω ≠ 0) : 0 < ∫ x in 0..ℓ, M x * (ω * u x).im ^ 2 := by
  have hM := h.continuous_weight
  have hu := h.continuous_u
  refine intervalIntegral.integral_pos h.length_pos (Continuous.continuousOn (by fun_prop))
    (fun x _ => mul_nonneg (h.weight_pos x).le (sq_nonneg _)) ?_
  by_contra! h4
  refine h.not_forall_im_mul_eq_zero him hω fun x => ?_
  obtain ⟨y, hy, hxy⟩ := h.periodic.exists_mem_Ico₀ h.length_pos x
  rw [hxy]
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    (nonpos_of_mul_nonpos_right (h4 y ⟨hy.1, hy.2.le⟩) (h.weight_pos y)) (sq_nonneg _))

/-- **The bound for the decay**: `27 ≤ -Re λ ∫ k` for every mode with an exponent that is not real
and a weight with the integral `1`. -/
theorem twentySeven_le (h : IsPeriodicMode ℓ s k M lam u v) (him : lam.im ≠ 0)
    (hM1 : ∫ x in 0..ℓ, M x = 1) : 27 ≤ -lam.re * ∫ x in 0..ℓ, k x := by
  have hk := h.continuous_speed
  have hM := h.continuous_weight
  have hu := h.continuous_u
  have hv := h.continuous_v
  have hi : ∀ {f : ℝ → ℝ}, Continuous f → IntervalIntegrable f volume 0 ℓ := fun hf =>
    hf.intervalIntegrable _ _
  have hre : ∀ {f : ℝ → ℂ}, Continuous f → (∫ x in 0..ℓ, f x).re = ∫ x in 0..ℓ, (f x).re :=
    fun hf => (reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 ℓ)).symm
  have him' : ∀ {f : ℝ → ℂ}, Continuous f → (∫ x in 0..ℓ, f x).im = ∫ x in 0..ℓ, (f x).im :=
    fun hf => (imCLM.intervalIntegral_comp_comm (hf.intervalIntegrable (μ := volume) 0 ℓ)).symm
  -- a rotation makes `∫ M u²` real and nonnegative
  obtain ⟨ω, hω, hωS⟩ := exists_rotation_sq_mul (∫ x in 0..ℓ, M x * u x ^ 2)
  have hω0 : ω ≠ 0 := norm_ne_zero_iff.1 (hω ▸ one_ne_zero)
  have hωn : normSq ω = 1 := by rw [normSq_eq_norm_sq, hω, one_pow]
  set R := ‖∫ x in 0..ℓ, (M x : ℂ) * u x ^ 2‖ with hR
  have hR0 : 0 ≤ R := norm_nonneg _
  have h0 : ∫ x in 0..ℓ, M x * (ω * u x) = 0 := by
    simp only [mul_left_comm _ ω]
    rw [intervalIntegral.integral_const_mul, h.integral_eq_zero fun h0 => him (by simp [h0]),
      mul_zero]
  have h1 : ∫ x in 0..ℓ, M x * (ω * u x) ^ 2 = R := by
    rw [← hωS, ← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring
  have h2 : lam * R = -∫ x in 0..ℓ, k x * (ω * v x) ^ 2 := by
    rw [← hωS, mul_left_comm, h.integral_sq_eq, mul_neg, ← intervalIntegral.integral_const_mul]
    congr 2
    funext x
    ring
  have h3 : lam.re * ∫ x in 0..ℓ, M x * normSq (ω * u x)
      = -∫ x in 0..ℓ, k x * normSq (ω * v x) := by
    simp only [normSq_mul, hωn, one_mul]
    exact h.integral_normSq_eq
  -- the moments in terms of the coordinates
  have e0 := congrArg re h0
  have e0' := congrArg im h0
  have e1 := congrArg re h1
  have e1' := congrArg im h1
  have e2 := congrArg re h2
  rw [hre (by fun_prop), zero_re] at e0
  rw [him' (by fun_prop), zero_im] at e0'
  rw [re_integral_mul_sq hM (by fun_prop), ofReal_re] at e1
  rw [him' (by fun_prop), ofReal_im] at e1'
  rw [re_mul_ofReal, neg_re, re_integral_mul_sq hk (by fun_prop), ← e1] at e2
  rw [integral_mul_normSq hM (by fun_prop), integral_mul_normSq hk (by fun_prop)] at h3
  simp only [re_ofReal_mul, im_ofReal_mul] at e0 e0' e1'
  have hXY : ∫ x in 0..ℓ, M x * ((ω * u x).re * (ω * u x).im) = 0 := by
    have e : ∀ x, M x * ((ω * u x) ^ 2).im = 2 * (M x * ((ω * u x).re * (ω * u x).im)) :=
      fun x => by
        rw [pow_two, mul_im]
        ring
    simp only [e] at e1'
    rw [intervalIntegral.integral_const_mul] at e1'
    exact (mul_eq_zero.1 e1').resolve_left two_ne_zero
  have hdX : ∀ x, HasDerivAt (fun x => (ω * u x).re) (k x * (ω * v x).re) x := fun x =>
    (reCLM.hasFDerivAt.comp_hasDerivAt x ((h.hasDerivAt_u x).const_mul ω)).congr_deriv (by
      rw [reCLM_apply, mul_left_comm, re_ofReal_mul])
  have hdY : ∀ x, HasDerivAt (fun x => (ω * u x).im) (k x * (ω * v x).im) x := fun x =>
    (imCLM.hasFDerivAt.comp_hasDerivAt x ((h.hasDerivAt_u x).const_mul ω)).congr_deriv (by
      rw [imCLM_apply, mul_left_comm, im_ofReal_mul])
  have hY := h.integral_mul_sq_im_pos him hω0
  have hX : 0 < ∫ x in 0..ℓ, M x * (ω * u x).re ^ 2 := by linarith
  have h4 := fiftyFour_le_rayleigh_add_mul_integral h.length_pos.le hk h.speed_pos hM
    (fun x => (h.weight_pos x).le) hM1 hdX hdY (by fun_prop) (by fun_prop)
    (by rw [h.periodic.eq]) (by rw [h.periodic.eq]) e0 e0' hXY hX hY
  have e3 : ∫ x in 0..ℓ, k x * (ω * v x).re ^ 2
      = -lam.re * ∫ x in 0..ℓ, M x * (ω * u x).re ^ 2 := by linarith
  have e4 : ∫ x in 0..ℓ, k x * (ω * v x).im ^ 2
      = -lam.re * ∫ x in 0..ℓ, M x * (ω * u x).im ^ 2 := by linarith
  rw [e3, e4, mul_div_cancel_right₀ _ hX.ne', mul_div_cancel_right₀ _ hY.ne'] at h4
  linarith

end PhysicsMath.Mathematics.IsPeriodicMode
