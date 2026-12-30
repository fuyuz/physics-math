module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.OscillatorModeSymmetry

/-!
# The oscillator with friction and an external force

A particle of unit mass on a spring with friction and an external force `f`,

`x'' + 2γ x' + ω₀² x = f(t)`.

## Physical assumptions
Newton's second law for one coordinate. The system is an input: a restoring force `-ω₀² x`
(the linear approximation of a force near a stable equilibrium), a friction `-2γ x'` proportional to
the velocity (an approximation) and a force `f` that does not depend on the motion.

## Main definitions
- `IsOscillatorMotion γ ω₀ f x v`
- `decayRate γ ω₀`: the exponential rate of the slowest free motion
- `greenKernel`, `forcedPosition`, `forcedVelocity`

## Main results
- `IsOscillatorMotion.position_eq_free`: all free motions, for the weak (`γ < ω₀`), the critical
  (`γ = ω₀`) and the strong (`γ > ω₀`) friction at once, with `cosMode (ω₀² - γ²)`
- `IsOscillatorMotion.tendsto_zero`: every free motion comes to rest
- `forall_tendsto_mul_exp_iff`: all free motions decay faster than `e^{-rt}` exactly if
  `r < decayRate γ ω₀`
- `decayRate_le`, `decayRate_eq_iff`: at a given `ω₀` this rate is largest at the critical friction
- `IsOscillatorMotion.position_eq`: every motion is a free motion plus `∫₀ᵗ G(t - s) f(s) ds`

## Not covered
Dry friction, a friction that is not proportional to the velocity, forces that are not continuous.

## References
- L. D. Landau, E. M. Lifshitz, *Mechanics*, §§22, 25, 26
-/

@[expose] public section

open Real Filter Topology MeasureTheory PhysicsMath.Mathematics

namespace PhysicsMath.ClassicalMechanics.ForcedMotion

/-- The position `x` and the velocity `v` of a particle of unit mass that obeys
`x'' + 2γ x' + ω₀² x = f`. -/
structure IsOscillatorMotion (γ ω₀ : ℝ) (f x v : ℝ → ℝ) : Prop where
  /-- `v` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt x (v t) t
  /-- Newton's second law with the spring, the friction and the force. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt v (f t - 2 * γ * v t - ω₀ ^ 2 * x t) t

variable {γ ω₀ r : ℝ} {f g x v y w : ℝ → ℝ}

/-- Superposition: the difference of two motions moves under the difference of the forces. -/
theorem IsOscillatorMotion.sub (h : IsOscillatorMotion γ ω₀ f x v)
    (h' : IsOscillatorMotion γ ω₀ g y w) :
    IsOscillatorMotion γ ω₀ (f - g) (x - y) (v - w) where
  hasDerivAt_position t := (h.hasDerivAt_position t).sub (h'.hasDerivAt_position t)
  hasDerivAt_velocity t := by
    refine ((h.hasDerivAt_velocity t).sub (h'.hasDerivAt_velocity t)).congr_deriv ?_
    simp only [Pi.sub_apply]
    ring

/-- Superposition: the sum of two motions moves under the sum of the forces. -/
theorem IsOscillatorMotion.add (h : IsOscillatorMotion γ ω₀ f x v)
    (h' : IsOscillatorMotion γ ω₀ g y w) :
    IsOscillatorMotion γ ω₀ (f + g) (x + y) (v + w) where
  hasDerivAt_position t := (h.hasDerivAt_position t).add (h'.hasDerivAt_position t)
  hasDerivAt_velocity t := by
    refine ((h.hasDerivAt_velocity t).add (h'.hasDerivAt_velocity t)).congr_deriv ?_
    simp only [Pi.add_apply]
    ring

/-! ### The free motion -/

/-- The free motion with `x 0 = a` and `x' 0 + γ a = b`. -/
noncomputable def freePosition (γ ω₀ a b t : ℝ) : ℝ :=
  exp (-γ * t) * (a * cosMode (ω₀ ^ 2 - γ ^ 2) t + b * sinMode (ω₀ ^ 2 - γ ^ 2) t)

/-- The velocity of `freePosition`. -/
noncomputable def freeVelocity (γ ω₀ a b t : ℝ) : ℝ :=
  -γ * freePosition γ ω₀ a b t + exp (-γ * t)
    * (a * (-(ω₀ ^ 2 - γ ^ 2) * sinMode (ω₀ ^ 2 - γ ^ 2) t) + b * cosMode (ω₀ ^ 2 - γ ^ 2) t)

@[simp]
theorem freePosition_zero (γ ω₀ a b : ℝ) : freePosition γ ω₀ a b 0 = a := by
  simp [freePosition]

@[simp]
theorem freeVelocity_zero (γ ω₀ a b : ℝ) : freeVelocity γ ω₀ a b 0 = b - γ * a := by
  simp [freeVelocity]
  ring

private theorem hasDerivAt_exp_neg_mul (γ t : ℝ) :
    HasDerivAt (fun s => exp (-γ * s)) (-γ * exp (-γ * t)) t := by
  simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-γ)).exp

/-- Free motions exist for all initial values. -/
theorem isOscillatorMotion_free (γ ω₀ a b : ℝ) :
    IsOscillatorMotion γ ω₀ 0 (freePosition γ ω₀ a b) (freeVelocity γ ω₀ a b) := by
  have hx : ∀ t, HasDerivAt (freePosition γ ω₀ a b) (freeVelocity γ ω₀ a b t) t := fun t =>
    (hasDerivAt_exp_neg_mul γ t).mul
      (((hasDerivAt_cosMode _ t).const_mul a).add ((hasDerivAt_sinMode _ t).const_mul b))
      |>.congr_deriv (by simp only [freeVelocity, freePosition, Pi.add_apply]; ring)
  refine ⟨hx, fun t => ?_⟩
  have h := ((hx t).const_mul (-γ)).add ((hasDerivAt_exp_neg_mul γ t).mul
    ((((hasDerivAt_sinMode (ω₀ ^ 2 - γ ^ 2) t).const_mul (-(ω₀ ^ 2 - γ ^ 2))).const_mul a).add
      ((hasDerivAt_cosMode (ω₀ ^ 2 - γ ^ 2) t).const_mul b)))
  refine h.congr_deriv ?_
  simp only [freeVelocity, freePosition, Pi.add_apply, Pi.zero_apply]
  ring

/-- **All free motions**: `x = e^{-γt} (x₀ C + (v₀ + γ x₀) S)` with `C`, `S` the solutions of
`y'' + (ω₀² - γ²) y = 0`. -/
theorem IsOscillatorMotion.position_eq_free (h : IsOscillatorMotion γ ω₀ 0 x v) :
    x = freePosition γ ω₀ (x 0) (v 0 + γ * x 0) := by
  have he : ∀ t, HasDerivAt (fun s => exp (γ * s)) (γ * exp (γ * t)) t := fun t => by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul γ).exp
  have h1 : ∀ t, HasDerivAt (fun s => exp (γ * s) * x s) (exp (γ * t) * (γ * x t + v t)) t :=
    fun t => ((he t).mul (h.hasDerivAt_position t)).congr_deriv (by ring)
  have h2 : ∀ t, HasDerivAt (fun s => exp (γ * s) * (γ * x s + v s))
      (-(ω₀ ^ 2 - γ ^ 2) * (exp (γ * t) * x t)) t := fun t => by
    refine ((he t).mul (((h.hasDerivAt_position t).const_mul γ).add
      (h.hasDerivAt_velocity t))).congr_deriv ?_
    simp only [Pi.add_apply, Pi.zero_apply]
    ring
  funext t
  have key := eq_cosMode_add_sinMode h1 h2 t
  simp only [mul_zero, exp_zero, one_mul] at key
  have e : exp (-γ * t) * exp (γ * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  rw [freePosition, add_comm (v 0), ← key, ← mul_assoc, e, one_mul]

/-- **Determinism**: two motions under the same force with the same initial position and velocity
coincide. -/
theorem IsOscillatorMotion.position_unique (h : IsOscillatorMotion γ ω₀ f x v)
    (h' : IsOscillatorMotion γ ω₀ f y w) (hx : x 0 = y 0) (hv : v 0 = w 0) : x = y := by
  have hd := h.sub h'
  rw [sub_self] at hd
  funext t
  have := congrFun hd.position_eq_free t
  simpa [freePosition, hx, hv, sub_eq_zero] using this

/-! ### The rate of decay -/

/-- The exponential rate of the slowest free motion: `γ` for `γ ≤ ω₀` and `γ - √(γ² - ω₀²)` for
strong friction. -/
noncomputable def decayRate (γ ω₀ : ℝ) : ℝ := if γ ≤ ω₀ then γ else γ - √(γ ^ 2 - ω₀ ^ 2)

private theorem tendsto_exp_neg {c : ℝ} (hc : c < 0) :
    Tendsto (fun t => exp (c * t)) atTop (𝓝 0) :=
  tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg hc).2 tendsto_id)

private theorem tendsto_free_mul_exp (hγ : 0 ≤ γ) (hω : 0 ≤ ω₀) (hr : r < decayRate γ ω₀)
    (a b : ℝ) : Tendsto (fun t => freePosition γ ω₀ a b t * exp (r * t)) atTop (𝓝 0) := by
  have e : ∀ t, freePosition γ ω₀ a b t * exp (r * t) = exp ((r - γ) * t)
      * (a * cosMode (ω₀ ^ 2 - γ ^ 2) t + b * sinMode (ω₀ ^ 2 - γ ^ 2) t) := fun t => by
    rw [freePosition, mul_right_comm, ← exp_add]
    congr 2
    ring
  simp only [e]
  rcases lt_trichotomy γ ω₀ with h | h | h
  · rw [decayRate, ite_eq_left h.le] at hr
    have hμ : 0 < ω₀ ^ 2 - γ ^ 2 := sub_pos.2 (pow_lt_pow_left₀ h hγ two_ne_zero)
    rw [cosMode_of_pos hμ, sinMode_of_pos hμ]
    refine squeeze_zero_norm (a := fun t => exp ((r - γ) * t)
      * (|a| + |b| / √(ω₀ ^ 2 - γ ^ 2))) (fun t => ?_) ?_
    · rw [norm_mul, norm_of_nonneg (exp_pos _).le]
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (exp_pos _).le
      · rw [norm_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
      · rw [norm_mul, norm_div, norm_of_nonneg (sqrt_nonneg _), mul_div_assoc']
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)) (sqrt_nonneg _)
    · simpa using (tendsto_exp_neg (sub_neg.2 hr)).mul_const (|a| + |b| / √(ω₀ ^ 2 - γ ^ 2))
  · rw [decayRate, ite_eq_left h.le] at hr
    rw [h, sub_self, cosMode_zero_param, sinMode_zero_param]
    have h1 := (tendsto_exp_neg (sub_neg.2 (h ▸ hr))).mul_const a
    have h2 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (ω₀ - r)
      (sub_pos.2 (h ▸ hr))).const_mul b
    rw [zero_mul] at h1
    rw [mul_zero] at h2
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr fun t => ?_
    rw [rpow_one, neg_sub]
    ring
  · rw [decayRate, ite_eq_right h.not_ge] at hr
    have hμ : ω₀ ^ 2 - γ ^ 2 < 0 := sub_neg.2 (pow_lt_pow_left₀ h hω two_ne_zero)
    rw [cosMode_of_neg hμ, sinMode_of_neg hμ, neg_sub]
    set κ := √(γ ^ 2 - ω₀ ^ 2) with hκ
    have hκ0 : 0 ≤ κ := sqrt_nonneg _
    have h1 := (tendsto_exp_neg (c := r - γ + κ) (by linarith)).mul_const ((a + b / κ) / 2)
    have h2 := (tendsto_exp_neg (c := r - γ - κ) (by linarith)).mul_const ((a - b / κ) / 2)
    have h3 := h1.add h2
    rw [zero_mul, zero_mul, add_zero] at h3
    refine h3.congr fun t => ?_
    dsimp only
    rw [cosh_eq, sinh_eq, sub_eq_add_neg (r - γ) κ, add_mul, add_mul (r - γ), exp_add, exp_add,
      neg_mul]
    ring

/-- **The slowest rate**: all free motions satisfy `x(t) e^{rt} → 0` exactly if
`r < decayRate γ ω₀`. -/
theorem forall_tendsto_mul_exp_iff (hγ : 0 ≤ γ) (hω : 0 ≤ ω₀) :
    (∀ x v, IsOscillatorMotion γ ω₀ 0 x v → Tendsto (fun t => x t * exp (r * t)) atTop (𝓝 0))
      ↔ r < decayRate γ ω₀ := by
  refine ⟨fun H => ?_, fun hr x v h => ?_⟩
  swap
  · have := tendsto_free_mul_exp hγ hω hr (x 0) (v 0 + γ * x 0)
    rwa [← h.position_eq_free] at this
  by_contra hr
  rw [not_lt] at hr
  have big : ∀ a b : ℝ, ¬ ∃ᶠ t in atTop, 1 ≤ freePosition γ ω₀ a b t * exp (r * t) := by
    intro a b hf
    have := (H _ _ (isOscillatorMotion_free γ ω₀ a b)).eventually_lt_const one_pos
    exact hf (this.mono fun t ht => not_le.2 ht)
  have one : ∀ s t : ℝ, decayRate γ ω₀ = s → 0 ≤ t → 1 ≤ exp (-s * t) * exp (r * t) := by
    intro s t hs ht
    rw [← exp_add, one_le_exp_iff, neg_mul, neg_add_eq_sub, sub_nonneg]
    exact mul_le_mul_of_nonneg_right (hs ▸ hr) ht
  rcases le_or_gt γ ω₀ with h | h
  · have hs : decayRate γ ω₀ = γ := ite_eq_left h
    have hμ : 0 ≤ ω₀ ^ 2 - γ ^ 2 := sub_nonneg.2 (pow_le_pow_left₀ hγ h 2)
    refine big 1 0 (frequently_atTop.2 fun T => ?_)
    obtain ⟨t, ht, ht0, hc⟩ : ∃ t ≥ T, 0 ≤ t ∧ cosMode (ω₀ ^ 2 - γ ^ 2) t = 1 := by
      rcases hμ.eq_or_lt with h0 | h0
      · exact ⟨max T 0, le_max_left _ _, le_max_right _ _, by rw [← h0, cosMode_zero_param]⟩
      · set Ω := √(ω₀ ^ 2 - γ ^ 2) with hΩ
        have hΩ0 : 0 < Ω := sqrt_pos.2 h0
        obtain ⟨n, hn⟩ := exists_nat_ge (T * Ω / (2 * π))
        refine ⟨n * (2 * π) / Ω, ?_, by positivity, ?_⟩
        · rw [ge_iff_le, le_div_iff₀ hΩ0]
          rwa [div_le_iff₀ (by positivity)] at hn
        · rw [cosMode_of_pos h0]
          simp only [← hΩ, mul_div_cancel₀ _ hΩ0.ne', cos_nat_mul_two_pi]
    refine ⟨t, ht, ?_⟩
    rw [freePosition, hc, zero_mul, add_zero, mul_one, mul_one]
    exact one γ t hs ht0
  · have hs : decayRate γ ω₀ = γ - √(γ ^ 2 - ω₀ ^ 2) := ite_eq_right h.not_ge
    have hμ : ω₀ ^ 2 - γ ^ 2 < 0 := sub_neg.2 (pow_lt_pow_left₀ h hω two_ne_zero)
    set κ := √(γ ^ 2 - ω₀ ^ 2) with hκ
    have hκ0 : κ ≠ 0 := (sqrt_pos.2 (by linarith)).ne'
    refine big 1 κ (frequently_atTop.2 fun T => ⟨max T 0, le_max_left _ _, ?_⟩)
    have e : freePosition γ ω₀ 1 κ (max T 0) = exp (-(γ - κ) * max T 0) := by
      rw [freePosition, cosMode_of_neg hμ, sinMode_of_neg hμ, neg_sub, ← hκ]
      simp only [one_mul, mul_div_cancel₀ _ hκ0, cosh_add_sinh, ← exp_add]
      congr 1
      ring
    rw [e]
    exact one _ _ hs (le_max_right _ _)

theorem decayRate_pos (hγ : 0 < γ) (hω : 0 < ω₀) : 0 < decayRate γ ω₀ := by
  unfold decayRate
  split_ifs with h
  · exact hγ
  · exact sub_pos.2 ((sqrt_lt' hγ).2 (sub_lt_self _ (pow_pos hω 2)))

/-- **Every free motion comes to rest** when there is friction. -/
theorem IsOscillatorMotion.tendsto_zero (h : IsOscillatorMotion γ ω₀ 0 x v) (hγ : 0 < γ)
    (hω : 0 < ω₀) : Tendsto x atTop (𝓝 0) := by
  have := (forall_tendsto_mul_exp_iff hγ.le hω.le).2 (decayRate_pos hγ hω) x v h
  simpa using this

/-- The velocity of a free motion tends to zero as well. -/
theorem IsOscillatorMotion.tendsto_velocity_zero (h : IsOscillatorMotion γ ω₀ 0 x v) (hγ : 0 < γ)
    (hω : 0 < ω₀) : Tendsto v atTop (𝓝 0) := by
  have hv : IsOscillatorMotion γ ω₀ 0 v (fun t => -(2 * γ * v t) - ω₀ ^ 2 * x t) := by
    refine ⟨fun t => (h.hasDerivAt_velocity t).congr_deriv (by simp), fun t => ?_⟩
    refine (((h.hasDerivAt_velocity t).const_mul (2 * γ)).neg.sub
      ((h.hasDerivAt_position t).const_mul (ω₀ ^ 2))).congr_deriv ?_
    simp only [Pi.zero_apply]
    ring
  exact hv.tendsto_zero hγ hω

/-- At a given `ω₀` no friction makes the slowest motion decay faster than the rate `ω₀`. -/
theorem decayRate_le (hω : 0 < ω₀) : decayRate γ ω₀ ≤ ω₀ := by
  unfold decayRate
  split_ifs with h
  · exact h
  · rw [not_le] at h
    rw [sub_le_comm]
    refine le_sqrt_of_sq_le ?_
    nlinarith [mul_pos hω (sub_pos.2 h)]

/-- **The critical friction brings the oscillator to rest fastest**: the rate `ω₀` is reached
exactly for `γ = ω₀`. -/
theorem decayRate_eq_iff (hω : 0 < ω₀) : decayRate γ ω₀ = ω₀ ↔ γ = ω₀ := by
  refine ⟨fun H => ?_, fun H => by rw [decayRate, ite_eq_left H.le, H]⟩
  unfold decayRate at H
  split_ifs at H with h
  · exact H
  · rw [not_le] at h
    have h1 : √(γ ^ 2 - ω₀ ^ 2) = γ - ω₀ := by linarith
    have h2 := sq_sqrt (sub_nonneg.2 (pow_le_pow_left₀ hω.le h.le 2))
    rw [h1] at h2
    nlinarith [mul_pos hω (sub_pos.2 h)]

/-! ### Any force: Green's function -/

/-- **Green's function** `G(t) = e^{-γt} sin(Ωt)/Ω` with `Ω² = ω₀² - γ²`, and its continuations
`t e^{-γt}` and `e^{-γt} sinh(κt)/κ` for critical and strong friction. -/
noncomputable def greenKernel (γ ω₀ t : ℝ) : ℝ := freePosition γ ω₀ 0 1 t

/-- The response `∫₀ᵗ G(t - s) f(s) ds` of the oscillator at rest to the force `f`. -/
noncomputable def forcedPosition (γ ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, greenKernel γ ω₀ (t - s) * f s

/-- The velocity `∫₀ᵗ G'(t - s) f(s) ds` of the response. -/
noncomputable def forcedVelocity (γ ω₀ : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, freeVelocity γ ω₀ 0 1 (t - s) * f s

/-- The response to a continuous force solves the equation of motion. -/
theorem isOscillatorMotion_forced (γ ω₀ : ℝ) (hf : Continuous f) :
    IsOscillatorMotion γ ω₀ f (forcedPosition γ ω₀ f) (forcedVelocity γ ω₀ f) := by
  set μ := ω₀ ^ 2 - γ ^ 2 with hμ
  have hC : Continuous (cosMode μ) := (contDiff_cosMode μ).continuous
  have hS : Continuous (sinMode μ) := (contDiff_sinMode μ).continuous
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, exp (γ * s) * cosMode μ s * f s with hP
  set Q : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, exp (γ * s) * sinMode μ s * f s with hQ
  have hPc : Continuous fun s => exp (γ * s) * cosMode μ s * f s := by fun_prop
  have hQc : Continuous fun s => exp (γ * s) * sinMode μ s * f s := by fun_prop
  have hPd : ∀ t, HasDerivAt P (exp (γ * t) * cosMode μ t * f t) t := fun t =>
    (hPc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hQd : ∀ t, HasDerivAt Q (exp (γ * t) * sinMode μ t * f t) t := fun t =>
    (hQc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have split : ∀ t s : ℝ, exp (-γ * (t - s)) = exp (-γ * t) * exp (γ * s) := fun t s => by
    rw [← exp_add]
    congr 1
    ring
  have hx : forcedPosition γ ω₀ f = fun t =>
      exp (-γ * t) * (sinMode μ t * P t - cosMode μ t * Q t) := by
    funext t
    have e : ∀ s, greenKernel γ ω₀ (t - s) * f s
        = exp (-γ * t) * sinMode μ t * (exp (γ * s) * cosMode μ s * f s)
          - exp (-γ * t) * cosMode μ t * (exp (γ * s) * sinMode μ s * f s) := fun s => by
      rw [greenKernel, freePosition, ← hμ, split, sinMode_sub]
      ring
    simp only [forcedPosition, e]
    rw [intervalIntegral.integral_sub ((hPc.intervalIntegrable _ _).const_mul _)
      ((hQc.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have cos_sub : ∀ t s, cosMode μ (t - s)
      = cosMode μ t * cosMode μ s + μ * sinMode μ t * sinMode μ s := fun t s => by
    have h1 : HasDerivAt (fun t => sinMode μ (t - s)) (cosMode μ (t - s)) t :=
      (hasDerivAt_sinMode μ (t - s)).comp_sub_const t s
    have h2 : HasDerivAt (fun t => sinMode μ (t - s))
        (cosMode μ t * cosMode μ s - -μ * sinMode μ t * sinMode μ s) t := by
      simp only [sinMode_sub]
      exact ((hasDerivAt_sinMode μ t).mul_const _).sub ((hasDerivAt_cosMode μ t).mul_const _)
    rw [h1.unique h2]
    ring
  have hv : forcedVelocity γ ω₀ f = fun t => -γ * forcedPosition γ ω₀ f t
      + exp (-γ * t) * (cosMode μ t * P t + μ * sinMode μ t * Q t) := by
    rw [hx]
    funext t
    have e : ∀ s, freeVelocity γ ω₀ 0 1 (t - s) * f s
        = exp (-γ * t) * (-γ * sinMode μ t + cosMode μ t)
            * (exp (γ * s) * cosMode μ s * f s)
          + exp (-γ * t) * (γ * cosMode μ t + μ * sinMode μ t)
            * (exp (γ * s) * sinMode μ s * f s) := fun s => by
      rw [freeVelocity, freePosition, ← hμ, split, sinMode_sub, cos_sub]
      ring
    simp only [forcedVelocity, e]
    rw [intervalIntegral.integral_add ((hPc.intervalIntegrable _ _).const_mul _)
      ((hQc.intervalIntegrable _ _).const_mul _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  have hxd : ∀ t, HasDerivAt (forcedPosition γ ω₀ f) (forcedVelocity γ ω₀ f t) t := fun t => by
    rw [hv]
    have := (hasDerivAt_exp_neg_mul γ t).mul (((hasDerivAt_sinMode μ t).mul (hPd t)).sub
      ((hasDerivAt_cosMode μ t).mul (hQd t)))
    rw [hx]
    refine this.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring
  refine ⟨hxd, fun t => ?_⟩
  have := ((hxd t).const_mul (-γ)).add ((hasDerivAt_exp_neg_mul γ t).mul
    (((hasDerivAt_cosMode μ t).mul (hPd t)).add
      (((hasDerivAt_sinMode μ t).const_mul μ).mul (hQd t))))
  rw [hv]
  refine this.congr_deriv ?_
  have e : exp (-γ * t) * exp (γ * t) = 1 := by
    rw [← exp_add, neg_mul, neg_add_cancel, exp_zero]
  have h1 := cosMode_sq_add μ t
  have hxt := congrFun hx t
  have hω : ω₀ ^ 2 = μ + γ ^ 2 := by rw [hμ]; ring
  simp only [Pi.add_apply, Pi.mul_apply]
  rw [hω, congrFun hv t, hxt]
  linear_combination (f t * (cosMode μ t ^ 2 + μ * sinMode μ t ^ 2)) * e + f t * h1

/-- **Every motion** under a continuous force is the free motion with the same initial values plus
`∫₀ᵗ G(t - s) f(s) ds`. -/
theorem IsOscillatorMotion.position_eq (h : IsOscillatorMotion γ ω₀ f x v) (hf : Continuous f)
    (t : ℝ) : x t = freePosition γ ω₀ (x 0) (v 0 + γ * x 0) t + forcedPosition γ ω₀ f t := by
  have hd := h.sub (isOscillatorMotion_forced γ ω₀ hf)
  rw [sub_self] at hd
  have := congrFun hd.position_eq_free t
  have h0 : forcedPosition γ ω₀ f 0 = 0 := intervalIntegral.integral_same
  have h0' : forcedVelocity γ ω₀ f 0 = 0 := intervalIntegral.integral_same
  simp only [Pi.sub_apply, h0, h0', sub_zero] at this
  rw [← this, sub_add_cancel]

end PhysicsMath.ClassicalMechanics.ForcedMotion
