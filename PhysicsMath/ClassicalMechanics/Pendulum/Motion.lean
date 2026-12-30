module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import PhysicsMath.Mathematics.AutonomousUniqueness
public import PhysicsMath.Mathematics.JacobiAmplitudePeriod
public import PhysicsMath.Mathematics.PendulumProfile
public import PhysicsMath.Mathematics.Tanhc

/-!
# The pendulum with a large amplitude

`θ'' = -ν² sin θ` with `ν² = g/ℓ`, the angle `θ` measured from the lowest position: the energy, the
three kinds of motion, and the periodic motion by Jacobi's amplitude.

## Physical assumptions
Newton's second law for a point mass on a rigid massless rod of length `ℓ` in a uniform field of
gravity, without friction. The constraint and the field are inputs. That this equation follows from
stationary action is shown for the pendulum with a moving support in
`Oscillations/ShakenPendulumEquation.lean` (there the angle is measured from the upper position).

## Main definitions
- `IsPendulumMotion ν θ v`, `pendulumEnergy`
- `separatrixAngle`, `releasedAngle`, `pendulumPeriod`

## Main results
- `IsPendulumMotion.energy_eq`: conservation of energy
- `IsPendulumMotion.abs_lt_pi`: with `E ≤ 2ν²` the pendulum never reaches the top, unless it rests
  there: **swinging** and the **separatrix**
- `IsPendulumMotion.tendsto_atTop_of_rotation`: with `E > 2ν²` the pendulum **rotates**
- `isPendulumMotion_separatrix`, `eq_separatrix`: the separatrix is
  `θ = 2 arcsin tanh(νt)`; it needs an infinite time to the top
- `eq_released`: the motion released at rest from `θ₀` is
  `2 arcsin (sin(θ₀/2) sn(νt + K))`
- `periodic_releasedAngle`, `le_of_periodic_releasedAngle`: its smallest period is `T = 4K/ν`,
  `K = F(π/2, sin(θ₀/2))`
-/

@[expose] public section

open Real Set Filter Topology PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.Pendulum

/-- A motion of the pendulum: angle `θ` and angular velocity `v` with `θ'' = -ν² sin θ`. -/
structure IsPendulumMotion (ν : ℝ) (θ v : ℝ → ℝ) : Prop where
  /-- `v` is the angular velocity. -/
  hasDerivAt_angle : ∀ t, HasDerivAt θ (v t) t
  /-- The equation of the pendulum. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt v (-(ν ^ 2 * sin (θ t))) t

/-- The energy `θ'²/2 + ν²(1 - cos θ)`, per `mℓ²`. -/
noncomputable def pendulumEnergy (ν θ v : ℝ) : ℝ := v ^ 2 / 2 + ν ^ 2 * (1 - cos θ)

variable {ν θ₀ : ℝ} {θ v η w : ℝ → ℝ}

/-- **Conservation of energy.** -/
theorem IsPendulumMotion.energy_eq (h : IsPendulumMotion ν θ v) (t s : ℝ) :
    pendulumEnergy ν (θ t) (v t) = pendulumEnergy ν (θ s) (v s) := by
  have hd : ∀ t, HasDerivAt (fun t => pendulumEnergy ν (θ t) (v t)) 0 t := fun t => by
    refine ((((h.hasDerivAt_velocity t).pow 2).div_const 2).add
      (((h.hasDerivAt_angle t).cos.const_sub 1).const_mul (ν ^ 2))).congr_deriv ?_
    push_cast
    ring
  exact is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) (fun t => (hd t).deriv) t s

/-- **Determinism**: angle and angular velocity at one time determine the motion. -/
theorem IsPendulumMotion.unique (h : IsPendulumMotion ν θ v) (h' : IsPendulumMotion ν η w)
    {t₀ : ℝ} (hθ : θ t₀ = η t₀) (hv : v t₀ = w t₀) : θ = η ∧ v = w := by
  have key := eq_of_hasDerivAt_contDiff (V := fun p : ℝ × ℝ => (p.2, -(ν ^ 2 * sin p.1)))
    (contDiff_snd.prodMk ((contDiff_const.mul (contDiff_sin.comp contDiff_fst)).neg))
    (f := fun t => (θ t, v t)) (g := fun t => (η t, w t))
    (fun t => (h.hasDerivAt_angle t).prodMk (h.hasDerivAt_velocity t))
    (fun t => (h'.hasDerivAt_angle t).prodMk (h'.hasDerivAt_velocity t)) (t₀ := t₀)
    (Prod.ext hθ hv)
  exact ⟨funext fun t => congrArg Prod.fst (congrFun key t),
    funext fun t => congrArg Prod.snd (congrFun key t)⟩

/-- **Swinging and the separatrix**: if the energy does not exceed the energy `2ν²` of the pendulum
resting at the top, a pendulum that starts below the top never reaches it. -/
theorem IsPendulumMotion.abs_lt_pi (h : IsPendulumMotion ν θ v) (h0 : |θ 0| < π)
    (hE : pendulumEnergy ν (θ 0) (v 0) ≤ 2 * ν ^ 2) (t : ℝ) : |θ t| < π := by
  have hθ : Continuous θ :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_angle t).continuousAt
  by_contra ht
  rw [not_lt] at ht
  obtain ⟨s, -, hs⟩ : ∃ s ∈ uIcc 0 t, |θ s| = π :=
    intermediate_value_uIcc (a := 0) (b := t) hθ.abs.continuousOn
      (mem_uIcc.2 (Or.inl ⟨h0.le, ht⟩))
  have hc : cos (θ s) = -1 := by rw [← cos_abs, hs, cos_pi]
  have hsin : sin (θ s) = 0 :=
    sin_eq_zero_iff_cos_eq.2 (Or.inr hc)
  have hv : v s = 0 := by
    have := h.energy_eq s 0
    rw [pendulumEnergy, hc] at this
    exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _))
  have rest : IsPendulumMotion ν (fun _ => θ s) (fun _ => 0) :=
    ⟨fun t => hasDerivAt_const t _, fun t => by
      simpa [hsin] using hasDerivAt_const t (0 : ℝ)⟩
  have := congrFun (h.unique rest (t₀ := s) rfl hv).1 0
  rw [this, hs] at h0
  exact lt_irrefl _ h0

/-- **Rotation**: with more energy than at the top, a pendulum that starts forwards turns for ever
in this direction. -/
theorem IsPendulumMotion.tendsto_atTop_of_rotation (h : IsPendulumMotion ν θ v)
    (hE : 2 * ν ^ 2 < pendulumEnergy ν (θ 0) (v 0)) (h0 : 0 < v 0) :
    (∀ t, 0 < v t) ∧ Tendsto θ atTop atTop := by
  set c := pendulumEnergy ν (θ 0) (v 0) - 2 * ν ^ 2 with hc
  have hc0 : 0 < c := sub_pos.2 hE
  have hb : ∀ t, 2 * c ≤ v t ^ 2 := fun t => by
    have := h.energy_eq t 0
    have h1 : ν ^ 2 * (1 - cos (θ t)) ≤ 2 * ν ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left (neg_one_le_cos (θ t)) (sq_nonneg ν)]
    rw [hc, ← this, pendulumEnergy]
    linarith
  have hv : Continuous v :=
    continuous_iff_continuousAt.2 fun t => (h.hasDerivAt_velocity t).continuousAt
  have hpos : ∀ t, 0 < v t := fun t => by
    by_contra ht
    rw [not_lt] at ht
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hv.continuousOn
      (mem_uIcc.2 (Or.inr ⟨ht, h0.le⟩))
    have := hb s
    rw [hs] at this
    linarith
  refine ⟨hpos, ?_⟩
  have hlow : ∀ t, √(2 * c) ≤ v t := fun t =>
    (sqrt_le_left (hpos t).le).2 (hb t)
  refine tendsto_atTop_mono' atTop (f₁ := fun t => θ 0 + √(2 * c) * t) ?_
    (tendsto_atTop_add_const_left _ _ (tendsto_id.const_mul_atTop (sqrt_pos.2 (by positivity))))
  filter_upwards [eventually_ge_atTop 0] with t ht
  have := Convex.mul_sub_le_image_sub_of_le_deriv (convex_univ) (f := θ)
    (fun t _ => (h.hasDerivAt_angle t).continuousAt.continuousWithinAt)
    (fun t _ => (h.hasDerivAt_angle t).differentiableAt.differentiableWithinAt)
    (C := √(2 * c)) (fun t _ => (h.hasDerivAt_angle t).deriv ▸ hlow t) 0 (mem_univ _) t
    (mem_univ _) ht
  rw [sub_zero] at this
  linarith

/-! ### The separatrix -/

/-- The motion on the separatrix, `2 arcsin tanh(νt)`. -/
noncomputable def separatrixAngle (ν t : ℝ) : ℝ := 2 * arcsin (tanh (ν * t))

/-- Its angular velocity `2ν/cosh(νt)`. -/
noncomputable def separatrixVelocity (ν t : ℝ) : ℝ := 2 * ν / cosh (ν * t)

private theorem cos_arcsin_tanh (x : ℝ) : cos (arcsin (tanh x)) = (cosh x)⁻¹ := by
  rw [cos_arcsin, one_sub_tanh_sq, one_div, sqrt_inv, sqrt_sq (cosh_pos x).le]

/-- `2 arcsin tanh(νt)` solves the equation of the pendulum. -/
theorem isPendulumMotion_separatrix (ν : ℝ) :
    IsPendulumMotion ν (separatrixAngle ν) (separatrixVelocity ν) := by
  have hlin : ∀ t : ℝ, HasDerivAt (fun s => ν * s) ν t := fun t => by
    simpa using (hasDerivAt_id' t).const_mul ν
  have hs : ∀ x : ℝ, sin (2 * arcsin (tanh x)) = 2 * sinh x / cosh x ^ 2 := fun x => by
    have h := abs_lt.1 (abs_tanh_lt_one x)
    rw [sin_two_mul, sin_arcsin h.1.le h.2.le, cos_arcsin_tanh, tanh_eq_sinh_div_cosh]
    field_simp
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h := abs_lt.1 (abs_tanh_lt_one (ν * t))
    have h1 := (hasDerivAt_arcsin h.1.ne' h.2.ne).comp t ((hasDerivAt_tanh (ν * t)).comp t (hlin t))
    refine (h1.const_mul 2).congr_deriv ?_
    have e : √(1 - tanh (ν * t) ^ 2) = (cosh (ν * t))⁻¹ := by
      rw [← cos_arcsin, cos_arcsin_tanh]
    rw [separatrixVelocity, e]
    have := (cosh_pos (ν * t)).ne'
    field_simp
  · have h1 := (hasDerivAt_const t (2 * ν)).div ((hasDerivAt_cosh (ν * t)).comp t (hlin t))
      (cosh_pos (ν * t)).ne'
    refine h1.congr_deriv ?_
    rw [separatrixAngle, hs]
    simp only [Function.comp_apply]
    ring

/-- The separatrix stays below the top for all times and approaches it: **the pendulum needs an
infinite time to reach the top**. -/
theorem separatrixAngle_lt_pi_and_tendsto (hν : 0 < ν) :
    (∀ t, |separatrixAngle ν t| < π) ∧ Tendsto (separatrixAngle ν) atTop (𝓝 π) := by
  have htanh : Tendsto tanh atTop (𝓝 1) := by
    have h : Tendsto (fun x : ℝ => 1 - 2 * (exp (-x) / (exp x + exp (-x)))) atTop
        (𝓝 (1 - 2 * 0)) := by
      refine tendsto_const_nhds.sub (tendsto_const_nhds.mul ?_)
      refine tendsto_exp_neg_atTop_nhds_zero.div_atTop
        (tendsto_atTop_mono (fun x => ?_) tendsto_exp_atTop)
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [mul_zero, sub_zero] at h
    refine h.congr fun x => ?_
    have : exp x + exp (-x) ≠ 0 := by positivity
    rw [tanh_eq]
    field_simp
    ring
  refine ⟨fun t => ?_, ?_⟩
  · have h := abs_lt.1 (abs_tanh_lt_one (ν * t))
    have h1 : -(π / 2) < arcsin (tanh (ν * t)) := neg_pi_div_two_lt_arcsin.2 h.1
    have h2 : arcsin (tanh (ν * t)) < π / 2 := arcsin_lt_pi_div_two.2 h.2
    rw [separatrixAngle, abs_lt]
    constructor <;> linarith
  · have h := ((continuous_arcsin.tendsto 1).comp
      (htanh.comp (tendsto_id.const_mul_atTop hν))).const_mul 2
    rw [arcsin_one] at h
    rwa [show 2 * (π / 2) = π by ring] at h

/-- Every motion through the lowest point with the energy of the top, going forwards, is the
separatrix. -/
theorem eq_separatrix (h : IsPendulumMotion ν θ v) (hν : 0 < ν) (hθ : θ 0 = 0)
    (hv : 0 < v 0) (hE : pendulumEnergy ν (θ 0) (v 0) = 2 * ν ^ 2) : θ = separatrixAngle ν := by
  refine (h.unique (isPendulumMotion_separatrix ν) (t₀ := 0) ?_ ?_).1
  · simp [separatrixAngle, hθ]
  · rw [pendulumEnergy, hθ, cos_zero] at hE
    simp only [separatrixVelocity, mul_zero, cosh_zero, div_one]
    exact (pow_left_inj₀ hv.le (by positivity) two_ne_zero).1 (by linear_combination 2 * hE)

/-! ### The motion released at rest -/

/-- The motion released at rest from the angle `θ₀`: `2 arcsin (k sin (am(νt + K, k)))` with
`k = sin(θ₀/2)` and `K = F(π/2, k)`. -/
noncomputable def releasedAngle (ν θ₀ t : ℝ) : ℝ :=
  2 * arcsin (sin (θ₀ / 2)
    * sin (jacobiAm (sin (θ₀ / 2)) (ν * t + ellipticF (sin (θ₀ / 2)) (π / 2))))

/-- Its angular velocity. -/
noncomputable def releasedVelocity (ν θ₀ t : ℝ) : ℝ :=
  2 * ν * sin (θ₀ / 2)
    * cos (jacobiAm (sin (θ₀ / 2)) (ν * t + ellipticF (sin (θ₀ / 2)) (π / 2)))

/-- The **period** `T = 4K(sin(θ₀/2))/ν`. -/
noncomputable def pendulumPeriod (ν θ₀ : ℝ) : ℝ := 4 * ellipticF (sin (θ₀ / 2)) (π / 2) / ν

/-- The modulus of an amplitude below the top. -/
theorem sin_half_sq_lt_one (h : θ₀ ∈ Ioo (-π) π) : sin (θ₀ / 2) ^ 2 < 1 := by
  have hc : 0 < cos (θ₀ / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [sin_sq]
  linarith [pow_pos hc 2]

theorem isPendulumMotion_released (ν : ℝ) (hθ : θ₀ ∈ Ioo (-π) π) :
    IsPendulumMotion ν (releasedAngle ν θ₀) (releasedVelocity ν θ₀) := by
  have hk := sin_half_sq_lt_one hθ
  set k := sin (θ₀ / 2) with hkd
  set K := ellipticF k (π / 2) with hK
  have hb : ∀ u, |k * sin u| < 1 := abs_mul_sin_lt_one hk
  have ham : ∀ t, HasDerivAt (fun s => jacobiAm k (ν * s + K))
      (√(1 - k ^ 2 * sin (jacobiAm k (ν * t + K)) ^ 2) * ν) t := fun t => by
    have hl : HasDerivAt (fun s => ν * s + K) ν t := by
      simpa using ((hasDerivAt_id' t).const_mul ν).add_const K
    exact (hasDerivAt_jacobiAm hk _).comp t hl
  have hsq : ∀ u, 0 < 1 - k ^ 2 * sin u ^ 2 := fun u => by
    rw [← mul_pow]
    exact sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (hb u))
  refine ⟨fun t => ?_, fun t => ?_⟩
  · have h := abs_lt.1 (hb (jacobiAm k (ν * t + K)))
    have h1 := (hasDerivAt_arcsin h.1.ne' h.2.ne).comp t ((ham t).sin.const_mul k)
    refine (h1.const_mul 2).congr_deriv ?_
    have := (sqrt_pos.2 (hsq (jacobiAm k (ν * t + K)))).ne'
    rw [releasedVelocity, ← hkd, ← hK, mul_pow]
    field_simp
  · refine ((ham t).cos.const_mul (2 * ν * k)).congr_deriv ?_
    have h := abs_lt.1 (hb (jacobiAm k (ν * t + K)))
    rw [releasedAngle, ← hkd, ← hK, sin_two_mul, sin_arcsin h.1.le h.2.le, cos_arcsin, mul_pow]
    ring

theorem releasedAngle_zero (ν : ℝ) (hθ : θ₀ ∈ Ioo (-π) π) : releasedAngle ν θ₀ 0 = θ₀ := by
  have hk := sin_half_sq_lt_one hθ
  rw [releasedAngle, mul_zero, zero_add, jacobiAm_ellipticF hk, sin_pi_div_two, mul_one,
    arcsin_sin (by linarith [hθ.1]) (by linarith [hθ.2])]
  ring

theorem releasedVelocity_zero (ν : ℝ) (hθ : θ₀ ∈ Ioo (-π) π) : releasedVelocity ν θ₀ 0 = 0 := by
  rw [releasedVelocity, mul_zero, zero_add, jacobiAm_ellipticF (sin_half_sq_lt_one hθ),
    cos_pi_div_two, mul_zero]

/-- **The motion released at rest** is `releasedAngle`. -/
theorem eq_released (h : IsPendulumMotion ν θ v) (hθ : θ₀ ∈ Ioo (-π) π) (h0 : θ 0 = θ₀)
    (hv : v 0 = 0) : θ = releasedAngle ν θ₀ :=
  (h.unique (isPendulumMotion_released ν hθ) (t₀ := 0)
    (by rw [h0, releasedAngle_zero ν hθ]) (by rw [hv, releasedVelocity_zero ν hθ])).1

/-- After half a period the pendulum is at the mirror image: `θ(t + T/2) = -θ(t)`. -/
theorem releasedAngle_add_half (hν : ν ≠ 0) (hθ : θ₀ ∈ Ioo (-π) π) (t : ℝ) :
    releasedAngle ν θ₀ (t + pendulumPeriod ν θ₀ / 2) = -releasedAngle ν θ₀ t := by
  have hk := sin_half_sq_lt_one hθ
  have e : ν * (t + pendulumPeriod ν θ₀ / 2) + ellipticF (sin (θ₀ / 2)) (π / 2)
      = ν * t + ellipticF (sin (θ₀ / 2)) (π / 2)
        + 2 * ellipticF (sin (θ₀ / 2)) (π / 2) := by
    rw [pendulumPeriod]
    field_simp
    ring
  rw [releasedAngle, releasedAngle, e, jacobiAm_add_two_mul hk, sin_add_pi, mul_neg, arcsin_neg,
    mul_neg]

/-- The motion released at rest is **periodic with the period `T`**. -/
theorem periodic_releasedAngle (hν : ν ≠ 0) (hθ : θ₀ ∈ Ioo (-π) π) :
    Function.Periodic (releasedAngle ν θ₀) (pendulumPeriod ν θ₀) := fun t => by
  rw [show t + pendulumPeriod ν θ₀
      = t + pendulumPeriod ν θ₀ / 2 + pendulumPeriod ν θ₀ / 2 by ring,
    releasedAngle_add_half hν hθ, releasedAngle_add_half hν hθ, neg_neg]

theorem pendulumPeriod_pos (hν : 0 < ν) (hθ : θ₀ ∈ Ioo (-π) π) : 0 < pendulumPeriod ν θ₀ := by
  have hk := sin_half_sq_lt_one hθ
  have h := strictMono_ellipticF hk pi_div_two_pos
  rw [ellipticF_zero] at h
  unfold pendulumPeriod
  positivity

/-- On the first half of a period the angle falls strictly from `θ₀` to `-θ₀`. -/
theorem strictAntiOn_releasedAngle (hν : 0 < ν) (hθ : θ₀ ∈ Ioo 0 π) :
    StrictAntiOn (releasedAngle ν θ₀) (Icc 0 (pendulumPeriod ν θ₀ / 2)) := by
  have hθ' : θ₀ ∈ Ioo (-π) π := ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hk := sin_half_sq_lt_one hθ'
  have hk0 : 0 < sin (θ₀ / 2) :=
    sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, pi_pos])
  set k := sin (θ₀ / 2) with hkd
  set K := ellipticF k (π / 2) with hK
  have hmem : ∀ t ∈ Icc 0 (pendulumPeriod ν θ₀ / 2),
      jacobiAm k (ν * t + K) ∈ Icc (π / 2) (π / 2 + π) := by
    intro t ht
    have e : ν * (pendulumPeriod ν θ₀ / 2) + K = K + 2 * K := by
      rw [pendulumPeriod, ← hkd, ← hK]
      field_simp
      ring
    have h1 : K ≤ ν * t + K := le_add_of_nonneg_left (mul_nonneg hν.le ht.1)
    have h2 : ν * t + K ≤ K + 2 * K := e ▸ by
      linarith [mul_le_mul_of_nonneg_left ht.2 hν.le]
    have a1 := (strictMono_jacobiAm hk).monotone h1
    have a2 := (strictMono_jacobiAm hk).monotone h2
    have b : jacobiAm k K = π / 2 := jacobiAm_ellipticF hk _
    rw [b] at a1
    rw [jacobiAm_add_two_mul hk, b] at a2
    exact ⟨a1, a2⟩
  intro s hs t ht hst
  have hm : jacobiAm k (ν * s + K) < jacobiAm k (ν * t + K) :=
    strictMono_jacobiAm hk (by linarith [mul_lt_mul_of_pos_left hst hν])
  have hsin : sin (jacobiAm k (ν * t + K)) < sin (jacobiAm k (ν * s + K)) := by
    have a := hmem s hs
    have b := hmem t ht
    have := strictMonoOn_sin
      (a := jacobiAm k (ν * s + K) - π) ⟨by linarith [a.1], by linarith [a.2]⟩
      (b := jacobiAm k (ν * t + K) - π) ⟨by linarith [b.1], by linarith [b.2]⟩
      (by linarith)
    rw [sin_sub_pi, sin_sub_pi] at this
    linarith
  have hb : ∀ u, k * sin u ∈ Icc (-1 : ℝ) 1 := fun u =>
    abs_le.1 (abs_mul_sin_lt_one hk u).le
  exact mul_lt_mul_of_pos_left (strictMonoOn_arcsin (hb _) (hb _)
    (mul_lt_mul_of_pos_left hsin hk0)) two_pos

/-- **`T` is the smallest period.** -/
theorem le_of_periodic_releasedAngle (hν : 0 < ν) (hθ : θ₀ ∈ Ioo 0 π) {P : ℝ} (hP : 0 < P)
    (h : Function.Periodic (releasedAngle ν θ₀) P) : pendulumPeriod ν θ₀ ≤ P := by
  have hθ' : θ₀ ∈ Ioo (-π) π := ⟨by linarith [hθ.1, pi_pos], hθ.2⟩
  have hanti := strictAntiOn_releasedAngle hν hθ
  have hT := pendulumPeriod_pos hν hθ'
  set T := pendulumPeriod ν θ₀ with hTd
  by_contra hc
  rw [not_le] at hc
  have h0 := releasedAngle_zero ν hθ'
  have hP0 : releasedAngle ν θ₀ P = θ₀ := by
    have := h 0
    rwa [zero_add, h0] at this
  have mem0 : (0 : ℝ) ∈ Icc 0 (T / 2) := ⟨le_rfl, by positivity⟩
  rcases le_or_gt P (T / 2) with hle | hgt
  · have := hanti mem0 ⟨hP.le, hle⟩ hP
    rw [h0, hP0] at this
    exact lt_irrefl _ this
  · have e := releasedAngle_add_half hν.ne' hθ' (P - T / 2)
    rw [← hTd, sub_add_cancel, hP0] at e
    have := hanti (a := P - T / 2) ⟨by linarith, by linarith⟩
      (b := T / 2) ⟨by positivity, le_rfl⟩ (by linarith)
    have e2 := releasedAngle_add_half hν.ne' hθ' 0
    rw [zero_add, ← hTd, h0] at e2
    rw [e2] at this
    linarith

end PhysicsMath.ClassicalMechanics.Pendulum
