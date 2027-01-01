module

public import PhysicsMath.Mathematics.SlopeCycleTurn
public import PhysicsMath.Mathematics.TurningCurve

/-!
# The inequality for a closed curve that turns once

For a closed curve of `TurningCurve.lean` with the total angle `2π` and `ρ ≤ 1` the inequality
`Λ ≤ ρ A` holds. This is the continuous form of `SlopeCycleTurn.lean`, with the same proof: the
phase `φ` increases by `2π`, two points whose phases differ by `π` have the same value of `w`, and
Wirtinger's inequality for a function of `w` that vanishes there is compared with the integrand
(`ClockComparison.lean`). Pure mathematics; no physical assumption is used.

## Main definitions
- `curvePhaseRate`: the derivative of the phase

## Main results
- `IsTurningCurve.integral_curvePhaseRate`: the phase increases by the total angle
- `IsTurningCurve.integral_weight_le`: **`Λ ≤ ρ A` if `Θ = 2π` and `ρ ≤ 1`**
-/

@[expose] public section

open Real Set

namespace PhysicsMath.Mathematics

/-- The derivative of the phase `θ + (log r + log (1 + w) / 2) / ρ`, where `θ` is the angle and `r`
the distance from the origin. -/
noncomputable def curvePhaseRate (ρ : ℝ) (k w Ω : ℝ → ℝ) (x : ℝ) : ℝ :=
  k x * (w x * (1 + w x) + (1 + ρ ^ 2) * Ω x ^ 2) / (2 * ρ * (1 + w x))

/-- The difference of the two integrands in terms of `dθ/dφ`. Here `C² = 1 + w`. -/
private theorem curve_identity {ρ k Ω C H τ l : ℝ} (hρ : 0 < ρ) (hk : 0 < k) (hΩ : 0 < Ω)
    (hC : 1 < C) :
    ρ * k - k * (Ω + 2 * (C ^ 2 - 1 - ρ * Ω) * Ω) + (ρ + l / ρ) * (k * (C ^ 2 - 1 - ρ * Ω))
      - (ρ / (1 + ρ ^ 2) - ρ / 2 / (C ^ 2 - 1) - l / (2 * ρ) / C ^ 2)
        * (k * ((1 + ρ ^ 2) * Ω ^ 2 - (C ^ 2 - 1) * C ^ 2))
      - (((C ^ 2 + τ * H ^ 2) / C ^ 2 * (k * ((1 + ρ ^ 2) * Ω ^ 2 - (C ^ 2 - 1) * C ^ 2)
          / (2 * C))) ^ 2
          / (k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2))
        - ((C - H) * (C + τ * H) / C) ^ 2
          * (k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2))) / (1 + ρ ^ 2)
      = k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2)
        * clockForm (ρ ^ 2) τ H l C
          (2 * ρ * C ^ 2 * Ω / ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2)) := by
  have hC0 : 0 < C := by linarith
  have hC1' : 0 < C ^ 2 - 1 := by nlinarith
  have hE : 0 < (C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2 := by positivity
  -- `turn_identity` with the slope `w / Ω` and `Q = 1 / (k Ω)`.
  have h := turn_identity (H := H) (τ := τ) (l := l) (x := (C ^ 2 - 1) / Ω) (Q := 1 / (k * Ω))
    hρ (by positivity) (by positivity) hC
  have eX : ((1 + ρ ^ 2) * (C ^ 2 - 1) - ((C ^ 2 - 1) / Ω) ^ 2 * C ^ 2)
        / ((C ^ 2 - 1) / Ω * (1 / (k * Ω)))
      = k * ((1 + ρ ^ 2) * Ω ^ 2 - (C ^ 2 - 1) * C ^ 2) := by field_simp
  have eR : (((C ^ 2 - 1) / Ω) ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))
        / (2 * ρ * ((C ^ 2 - 1) / Ω) * (1 / (k * Ω)) * C ^ 2)
      = k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2) := by
    field_simp
  have eS : 2 * ((C ^ 2 - 1) / Ω) * ρ * C ^ 2
        / (((C ^ 2 - 1) / Ω) ^ 2 * C ^ 2 + (1 + ρ ^ 2) * (C ^ 2 - 1))
      = 2 * ρ * C ^ 2 * Ω / ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) := by
    field_simp
  rw [eX, eR, eS] at h
  rw [← h]
  generalize ((((C ^ 2 + τ * H ^ 2) / C ^ 2) * (k * ((1 + ρ ^ 2) * Ω ^ 2 - (C ^ 2 - 1) * C ^ 2)
          / (2 * C))) ^ 2
          / (k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2))
        - ((C - H) * (C + τ * H) / C) ^ 2
          * (k * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω ^ 2) / (2 * ρ * C ^ 2))) / (1 + ρ ^ 2) = Z
  field_simp
  ring

namespace IsTurningCurve

variable {ρ ℓ : ℝ} {k M w Ω : ℝ → ℝ}

theorem continuous_curvePhaseRate (h : IsTurningCurve ρ ℓ k M w Ω) :
    Continuous (curvePhaseRate ρ k w Ω) := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hρ := h.rho_pos
  unfold curvePhaseRate
  refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
  have := h.w_pos x
  positivity

theorem curvePhaseRate_pos (h : IsTurningCurve ρ ℓ k M w Ω) (x : ℝ) :
    0 < curvePhaseRate ρ k w Ω x := by
  have h1 := h.w_pos x
  have h2 := h.speed_pos x
  have h3 := h.omega_pos x
  have hρ := h.rho_pos
  unfold curvePhaseRate
  positivity

/-- The phase increases by the total angle. -/
theorem integral_curvePhaseRate (h : IsTurningCurve ρ ℓ k M w Ω) :
    ∫ x in 0..ℓ, curvePhaseRate ρ k w Ω x = ∫ x in 0..ℓ, k x * Ω x := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hφ := h.continuous_curvePhaseRate
  have hρ := h.rho_pos.ne'
  have h0 : ∀ x, 1 + w x ≠ 0 := fun x => by linarith [h.w_pos x]
  have e1 : ∀ x, k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2) / (1 + w x) * (2 * ρ)⁻¹
      = curvePhaseRate ρ k w Ω x - k x * Ω x - ρ⁻¹ * (k x * (w x - ρ * Ω x)) := fun x => by
    have := h0 x
    unfold curvePhaseRate
    field_simp
    ring
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (fun x _ => (((h.hasDerivAt_w x).const_add 1).log (h0 x)).mul_const (2 * ρ)⁻¹)
    (by simp only [e1]; exact Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [e1, h.w_closed, sub_self] at h1
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    h.integral_radial] at h1
  linarith

/-- The integral of the weight in terms of the curve. -/
theorem integral_weight_eq (h : IsTurningCurve ρ ℓ k M w Ω) :
    ∫ x in 0..ℓ, M x = ∫ x in 0..ℓ, k x * (Ω x + 2 * (w x - ρ * Ω x) * Ω x) := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hM := h.continuous_weight
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ℓ)
    (fun x _ => h.hasDerivAt_omega x) (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [h.omega_closed, sub_self, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)] at h1
  linarith

/-- Two points whose phases differ by `π` have the same value of `w`. The phase is shifted such that
these points are the zeros of its sine. -/
private theorem exists_same_value (h : IsTurningCurve ρ ℓ k M w Ω)
    (hΘ : ∫ x in 0..ℓ, k x * Ω x = 2 * π) : ∃ s₀ h₀ : ℝ, ∀ x ∈ Icc 0 ℓ,
      sin ((∫ y in 0..x, curvePhaseRate ρ k w Ω y) - s₀) = 0 → w x = h₀ := by
  have hφ := h.continuous_curvePhaseRate
  have hd : ∀ x, HasDerivAt (fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y)
      (curvePhaseRate ρ k w Ω x) x := fun x => (hφ.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hm : StrictMono fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y :=
    strictMono_of_hasDerivAt_pos hd h.curvePhaseRate_pos
  have hc : Continuous fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y :=
    continuous_iff_continuousAt.2 fun x => (hd x).continuousAt
  have h1 := h.integral_curvePhaseRate.trans hΘ
  set φ : ℝ → ℝ := fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y with hφdef
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have hφℓ : φ ℓ = 2 * π := h1
  obtain ⟨W, hWc, hWr, hW⟩ := exists_continuous_glue (p := fun _ => 0) (e := fun _ => ℓ)
    (v := fun _ => w 0) (Φ := fun n => n * (2 * π)) (φ := fun _ => φ) (g := fun _ => w)
    (fun _ => h.length_pos.le) (fun _ => hc.continuousOn) (fun _ => hm.strictMonoOn _)
    (fun _ => h.continuous_w.continuousOn) (fun _ => rfl) (fun _ => h.w_closed)
    (fun n => by
      rw [hφ0, hφℓ]
      push_cast
      ring) 1
  have hW' : ∀ x ∈ Icc 0 ℓ, W (φ x) = w x := fun x hx => by
    have h2 := hW 0 one_pos x hx
    rwa [hφ0, Nat.cast_zero, zero_mul, zero_add, sub_zero] at h2
  obtain ⟨s₀, h₀, hs⟩ := exists_antipodal hWc (by
    have h2 := hW' 0 (left_mem_Icc.2 h.length_pos.le)
    have h3 := hW' ℓ (right_mem_Icc.2 h.length_pos.le)
    rw [hφ0] at h2
    rw [hφℓ] at h3
    rw [h2, h3, h.w_closed])
  refine ⟨s₀, h₀, fun x hx hsin => ?_⟩
  rw [← hW' x hx]
  exact hs _ ⟨hφ0 ▸ hm.monotone hx.1, hφℓ ▸ hm.monotone hx.2⟩ hsin

/-- The pointwise inequality behind `integral_weight_le`. The phase is shifted by `s₀`, and where
its sine vanishes `1 + w = H²`. -/
private theorem exists_hasDerivAt_turning (h : IsTurningCurve ρ ℓ k M w Ω) {τ H l s₀ x : ℝ}
    (hl : ∀ C : ℝ, 1 < C → ∀ s : ℝ, 0 ≤ clockForm (ρ ^ 2) τ H l C s)
    (h0 : sin ((∫ y in 0..x, curvePhaseRate ρ k w Ω y) - s₀) = 0 → √(1 + w x) = H) :
    ∃ d, HasDerivAt (fun x => -(ρ / (1 + ρ ^ 2) * w x
        - ρ / 2 * log (w x) - l / (2 * ρ) * log (1 + w x))
        - turnPotential τ H (w x) ((∫ y in 0..x, curvePhaseRate ρ k w Ω y) - s₀)
          / (1 + ρ ^ 2)) d x
      ∧ 0 ≤ ρ * k x - k x * (Ω x + 2 * (w x - ρ * Ω x) * Ω x)
        + (ρ + l / ρ) * (k x * (w x - ρ * Ω x)) + d := by
  have hρ := h.rho_pos
  set φ : ℝ → ℝ := fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y with hφdef
  have hw0 := h.w_pos x
  have hk0 := h.speed_pos x
  have hΩ0 := h.omega_pos x
  have dw := h.hasDerivAt_w x
  have dφ : HasDerivAt (fun x => φ x - s₀) (curvePhaseRate ρ k w Ω x) x :=
    ((h.continuous_curvePhaseRate.integral_hasStrictDerivAt 0 x).hasDerivAt).sub_const s₀
  have hφ := h.curvePhaseRate_pos x
  have dC := (dw.const_add 1).sqrt (by positivity)
  have hC0 : 0 < √(1 + w x) := by positivity
  have hC1 : 1 < √(1 + w x) := lt_sqrt_of_sq_lt (by linarith)
  have hC2 : √(1 + w x) ^ 2 = 1 + w x := sq_sqrt (by positivity)
  obtain ⟨y, hy, hyle⟩ := exists_hasDerivAt_sq_mul_cot
    (((dC.sub_const H).mul (dC.add_const (τ * H))).div dC hC0.ne') dφ hφ
    (fun hsin => by rw [Pi.div_apply, Pi.mul_apply, h0 hsin, sub_self, zero_mul, zero_div])
  have d1 := (((dw.const_mul (ρ / (1 + ρ ^ 2))).sub ((dw.log hw0.ne').const_mul (ρ / 2))).sub
    (((dw.const_add 1).log (by positivity)).const_mul (l / (2 * ρ)))).neg
  refine ⟨_, d1.sub (hy.div_const (1 + ρ ^ 2)), ?_⟩
  have hI := curve_identity (H := H) (τ := τ) (l := l) hρ hk0 hΩ0 hC1
  have hnn := hl _ hC1
    (2 * ρ * √(1 + w x) ^ 2 * Ω x / ((√(1 + w x) ^ 2 - 1) * √(1 + w x) ^ 2
      + (1 + ρ ^ 2) * Ω x ^ 2))
  set C := √(1 + w x) with hCdef
  have hwC : w x = C ^ 2 - 1 := by rw [hC2]; ring
  have hrate : curvePhaseRate ρ k w Ω x
      = k x * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω x ^ 2) / (2 * ρ * C ^ 2) := by
    rw [curvePhaseRate, hwC]
    ring
  have hnn2 := mul_nonneg hφ.le hnn
  rw [hrate, ← hI] at hnn2
  have hy1 : y ≤ ((C ^ 2 + τ * H ^ 2) / C ^ 2
        * (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - (C ^ 2 - 1) * C ^ 2) / (2 * C))) ^ 2
        / (k x * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω x ^ 2) / (2 * ρ * C ^ 2))
      - ((C - H) * (C + τ * H) / C) ^ 2
        * (k x * ((C ^ 2 - 1) * C ^ 2 + (1 + ρ ^ 2) * Ω x ^ 2) / (2 * ρ * C ^ 2)) := by
    refine hyle.trans_eq ?_
    rw [hrate]
    simp only [Pi.div_apply, Pi.mul_apply, ← hCdef]
    rw [hwC]
    congr 3
    field_simp
    ring
  have hy2 := div_le_div_of_nonneg_right hy1 (by positivity : 0 ≤ 1 + ρ ^ 2)
  have h2 : ρ / (1 + ρ ^ 2) * (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2))
        - ρ / 2 * (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2) / w x)
        - l / (2 * ρ) * (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - w x - w x ^ 2) / (1 + w x))
      = (ρ / (1 + ρ ^ 2) - ρ / 2 / (C ^ 2 - 1) - l / (2 * ρ) / C ^ 2)
        * (k x * ((1 + ρ ^ 2) * Ω x ^ 2 - (C ^ 2 - 1) * C ^ 2)) := by
    rw [hC2, add_sub_cancel_left]
    ring
  rw [h2]
  rw [← hwC] at hnn2 hy2 ⊢
  linarith

/-- **The inequality for one turn**: `Λ ≤ ρ A` for a closed curve with the total angle `2π` and
`ρ ≤ 1`. -/
theorem integral_weight_le (h : IsTurningCurve ρ ℓ k M w Ω) (hρ1 : ρ ≤ 1)
    (hΘ : ∫ x in 0..ℓ, k x * Ω x = 2 * π) : ∫ x in 0..ℓ, M x ≤ ρ * ∫ x in 0..ℓ, k x := by
  have hk := h.continuous_speed
  have hw := h.continuous_w
  have hΩ := h.continuous_omega
  have hρ := h.rho_pos
  obtain ⟨s₀, h₀, hs⟩ := h.exists_same_value hΘ
  obtain ⟨τ, hτ, hcomp⟩ := exists_clock_comparison (pow_pos hρ 2) (pow_le_one₀ hρ.le hρ1)
  set H := √(1 + max h₀ 0) with hH
  obtain ⟨l, hl⟩ := hcomp H (one_le_sqrt.2 (by linarith [le_max_right h₀ 0]))
  set φ : ℝ → ℝ := fun x => ∫ y in 0..x, curvePhaseRate ρ k w Ω y with hφdef
  have hder : ∀ x ∈ Icc 0 ℓ, ∃ d, HasDerivAt (fun x => -(ρ / (1 + ρ ^ 2) * w x
      - ρ / 2 * log (w x) - l / (2 * ρ) * log (1 + w x))
      - turnPotential τ H (w x) (φ x - s₀) / (1 + ρ ^ 2)) d x
      ∧ 0 ≤ ρ * k x - k x * (Ω x + 2 * (w x - ρ * Ω x) * Ω x)
        + (ρ + l / ρ) * (k x * (w x - ρ * Ω x)) + d := fun x hx =>
    h.exists_hasDerivAt_turning hl fun hsin => by
      rw [hH, ← hs x hx hsin, max_eq_left (h.w_pos x).le]
  choose! d hd hd0 using hder
  have hφℓ : φ ℓ = 2 * π := h.integral_curvePhaseRate.trans hΘ
  have hφ0 : φ 0 = 0 := intervalIntegral.integral_same
  have key := integral_nonneg_of_add_deriv h.length_pos.le (by fun_prop) hd hd0 (by
    simp only [h.w_closed]
    rw [hφℓ, hφ0, show 2 * π - s₀ = 0 - s₀ + 2 * π by ring, turnPotential_add_two_pi])
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, h.integral_radial, ← h.integral_weight_eq] at key
  linarith

end IsTurningCurve

end PhysicsMath.Mathematics
