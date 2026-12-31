module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Electromagnetism.ParticleBeams.RelativisticMotion
public import PhysicsMath.Optics.Interference.Grating

/-!
# The undulator (Motz)

An electron (charge `q = -e`) flies through the field `B = B₀ cos(k z) ŷ`. Its energy is constant,
`γ v_x = K sin(kz)` with the strength `K = -qB₀/(mk)`, and it needs for every period `λ = 2π/k`
of the magnet the same time `T`. Waves from successive periods add up in the direction `θ` for the
wavelengths `(T - λ cos θ)/n`; `N` periods give the intensity `sin²(πNx)/sin²(πx)`, lines of the
relative width `1/N`. For large `γ` and `θ = ϑ/γ`,
`γ²(T - λ cos θ)/λ → (1 + K²/2 + ϑ²)/2`.

## Physical assumptions
- Inputs that describe the system: the field of the magnet on the path (it solves Maxwell's
  equations only approximately), no radiation reaction, and each period sends the same wave,
  retarded in time and place.

Units with `c = 1`.

## Main definitions
- `undulatorField`, `undulatorStrength`, `undulatorPeriodTime`

## Main results
- `IsUndulatorPassage.velocity_x`, `velocity_z`, `periodic`, `periodic_x`
- `IsUndulatorPassage.retardation`, `undulator_maxima`, `undulator_intensity`, `undulator_zero`
- `tendsto_undulator_wavelength`

## Not covered
The angular distribution of each harmonic, the radiated power.

## References
- H. Motz, *Applications of the radiation from fast electron beams*, J. Appl. Phys. **22**, 527
  (1951), doi 10.1063/1.1700002
-/

@[expose] public section

open Matrix Real Filter MeasureTheory Set PhysicsMath.Electromagnetism.Electrostatics
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

/-- The field `B₀ cos(kz)` across the path. -/
noncomputable def undulatorField (B₀ k : ℝ) (_ : ℝ) (y : Space) : Space :=
  ![0, B₀ * cos (k * y 2), 0]

/-- The **strength** `K = -qB₀/(mk)`, positive for electrons in a positive field. -/
noncomputable def undulatorStrength (q m B₀ k : ℝ) : ℝ := -(q * B₀) / (m * k)

/-- The square of the velocity along the axis at the place `z`. -/
noncomputable def axialSpeedSq (γ K k z : ℝ) : ℝ := 1 - (1 + K ^ 2 * sin (k * z) ^ 2) / γ ^ 2

/-- The time for one period of the magnet, `∫₀^λ dz / v_z`. -/
noncomputable def undulatorPeriodTime (γ K k : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..2 * π / k, (√(axialSpeedSq γ K k z))⁻¹

variable {q m B₀ k γ K : ℝ} {x v : ℝ → Space}

theorem axialSpeedSq_pos (hK : 1 + K ^ 2 < γ ^ 2) (z : ℝ) : 0 < axialSpeedSq γ K k z := by
  have h0 : 0 < γ ^ 2 := by linarith [sq_nonneg K]
  rw [axialSpeedSq, sub_pos, div_lt_one h0]
  have := mul_le_of_le_one_right (sq_nonneg K) (sin_sq_le_one (k * z))
  linarith

theorem continuous_inv_axialSpeed (hK : 1 + K ^ 2 < γ ^ 2) :
    Continuous fun z => (√(axialSpeedSq γ K k z))⁻¹ := by
  have h : Continuous (axialSpeedSq γ K k) := by
    unfold axialSpeedSq
    fun_prop
  exact h.sqrt.inv₀ fun z => (sqrt_pos.2 (axialSpeedSq_pos hK z)).ne'

/-- The data of an electron that enters the magnet at `z = 0` along the axis, with the energy
`γ m`, strong enough to pass. -/
structure IsUndulatorPassage (q m B₀ k γ : ℝ) (x v : ℝ → Space) : Prop where
  /-- The equation of motion. -/
  motion : IsRelativisticChargeMotion q m 0 (undulatorField B₀ k) x v
  mass_pos : 0 < m
  wave_pos : 0 < k
  /-- `γ` is the Lorentz factor. -/
  gamma_eq : γ = (√(1 - v 0 ⬝ᵥ v 0))⁻¹
  /-- The electron is never turned back. -/
  passes : 1 + undulatorStrength q m B₀ k ^ 2 < γ ^ 2
  start : x 0 2 = 0
  start_vx : v 0 0 = 0
  start_vy : v 0 1 = 0
  forward : 0 < v 0 2

namespace IsUndulatorPassage

variable (h : IsUndulatorPassage q m B₀ k γ x v)

include h

theorem gamma_pos : 0 < γ := by
  rw [h.gamma_eq]
  exact inv_pos.2 (sqrt_pos.2 (sub_pos.2 (h.motion.subluminal 0)))

private theorem velocity_components (t : ℝ) :
    HasDerivAt (fun s => v s 0) (q / (m * γ) * -(v t 2 * (B₀ * cos (k * x t 2)))) t ∧
      HasDerivAt (fun s => v s 1) 0 t := by
  have hc := h.motion.isChargeMotion h.mass_pos.ne'
  rw [← h.gamma_eq] at hc
  have hv := hasDerivAt_pi.1
    (hc.hasDerivAt_velocity (mul_ne_zero h.mass_pos.ne' h.gamma_pos.ne') t)
  constructor
  · refine (hv 0).congr_deriv ?_
    simp [undulatorField, cross_apply]
  · refine (hv 1).congr_deriv ?_
    simp [undulatorField, cross_apply]

theorem velocity_y (t : ℝ) : v t 1 = 0 := by
  have e := is_const_of_deriv_eq_zero
    (fun s => (h.velocity_components s).2.differentiableAt)
    (fun s => (h.velocity_components s).2.deriv) t 0
  rw [e, h.start_vy]

/-- **The transverse velocity**: `γ v_x = K sin(kz)`. -/
theorem velocity_x (t : ℝ) :
    γ * v t 0 = undulatorStrength q m B₀ k * sin (k * x t 2) := by
  have hm := h.mass_pos.ne'
  have hk := h.wave_pos.ne'
  have hγ := h.gamma_pos.ne'
  have hd : ∀ s, HasDerivAt
      (fun s => γ * v s 0 - undulatorStrength q m B₀ k * sin (k * x s 2)) 0 s := fun s => by
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine (((h.velocity_components s).1.const_mul γ).sub
      (((hz.const_mul k).sin).const_mul _)).congr_deriv ?_
    rw [undulatorStrength]
    field_simp
    ring
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h.start_vx, h.start] at e
  simpa [sub_eq_zero] using e

/-- The velocity along the axis is `√(1 - (1 + K² sin² kz)/γ²)`: it never changes sign. -/
theorem velocity_z (t : ℝ) :
    v t 2 = √(axialSpeedSq γ (undulatorStrength q m B₀ k) k (x t 2)) := by
  have hγ := h.gamma_pos.ne'
  have hsq : ∀ s, v s 2 ^ 2
      = axialSpeedSq γ (undulatorStrength q m B₀ k) k (x s 2) := fun s => by
    have hsp := h.motion.speed_const h.mass_pos.ne' s
    have hV : 1 - v 0 ⬝ᵥ v 0 = (γ ^ 2)⁻¹ := by
      rw [h.gamma_eq, inv_pow, inv_inv, sq_sqrt (sub_pos.2 (h.motion.subluminal 0)).le]
    have hx : v s 0 = undulatorStrength q m B₀ k * sin (k * x s 2) / γ := by
      rw [← h.velocity_x, mul_div_cancel_left₀ _ hγ]
    have hd : v s ⬝ᵥ v s = v s 0 ^ 2 + v s 1 ^ 2 + v s 2 ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, sq]
    rw [hd, h.velocity_y, hx, div_pow, mul_pow] at hsp
    rw [axialSpeedSq, add_div, one_div]
    linear_combination hsp - hV
  have hne : ∀ s, v s 2 ≠ 0 := fun s h0 => by
    have := axialSpeedSq_pos (k := k) h.passes (x s 2)
    rw [← hsq s, h0] at this
    simp at this
  have hcont : Continuous fun s => v s 2 := by
    have hc := h.motion.isChargeMotion h.mass_pos.ne'
    rw [← h.gamma_eq] at hc
    exact continuous_iff_continuousAt.2 fun s => (hasDerivAt_pi.1
      (hc.hasDerivAt_velocity (mul_ne_zero h.mass_pos.ne' hγ) s) 2).continuousAt
  have hpos : 0 < v t 2 := by
    by_contra hle
    obtain ⟨s, hs⟩ := mem_range_of_exists_le_of_exists_ge hcont ⟨t, not_lt.1 hle⟩
      ⟨0, h.forward.le⟩
    exact hne s hs
  rw [← hsq, sqrt_sq hpos.le]

/-- **The time of flight**: `t = ∫₀^{z(t)} dz / v_z`. -/
theorem integral_eq_time (t : ℝ) :
    ∫ z in (0 : ℝ)..x t 2, (√(axialSpeedSq γ (undulatorStrength q m B₀ k) k z))⁻¹ = t := by
  set f := fun z => (√(axialSpeedSq γ (undulatorStrength q m B₀ k) k z))⁻¹ with hf
  have hc : Continuous f := continuous_inv_axialSpeed h.passes
  have hd : ∀ s, HasDerivAt (fun s => (∫ z in (0 : ℝ)..x s 2, f z) - s) 0 s := fun s => by
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine (((hc.integral_hasStrictDerivAt 0 (x s 2)).hasDerivAt.comp s hz).sub
      (hasDerivAt_id' s)).congr_deriv ?_
    rw [h.velocity_z, hf]
    exact sub_eq_zero.2 (inv_mul_cancel₀ (sqrt_pos.2 (axialSpeedSq_pos h.passes _)).ne')
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [h.start, intervalIntegral.integral_same, sub_zero] at e
  exact sub_eq_zero.1 e

/-- **The motion repeats**: after the time `T` the electron is one period further, with the same
velocity across. -/
theorem periodic (t : ℝ) :
    x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 2 = x t 2 + 2 * π / k ∧
      v (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 0 = v t 0 := by
  set K := undulatorStrength q m B₀ k with hK
  set T := undulatorPeriodTime γ K k with hT
  set f := fun z => (√(axialSpeedSq γ K k z))⁻¹ with hf
  have hk := h.wave_pos.ne'
  have hc : Continuous f := continuous_inv_axialSpeed h.passes
  have hp : Function.Periodic f (2 * π / k) := fun z => by
    have e : k * (z + 2 * π / k) = k * z + 2 * π := by
      field_simp
    simp only [hf, axialSpeedSq, e, sin_add_two_pi]
  have hmono : StrictMono fun z => ∫ y in (0 : ℝ)..z, f y :=
    strictMono_of_hasDerivAt_pos (fun z => (hc.integral_hasStrictDerivAt 0 z).hasDerivAt)
      fun z => inv_pos.2 (sqrt_pos.2 (axialSpeedSq_pos h.passes z))
  have hz : x (t + T) 2 = x t 2 + 2 * π / k := by
    refine hmono.injective ?_
    have h1 := h.integral_eq_time (t + T)
    have h2 := h.integral_eq_time t
    have h3 := hp.intervalIntegral_add_eq_add 0 (x t 2) fun a b => hc.intervalIntegrable a b
    rw [zero_add] at h3
    rw [h1, h3, h2, hT, undulatorPeriodTime]
  refine ⟨hz, mul_left_cancel₀ h.gamma_pos.ne' ?_⟩
  have e : k * (x t 2 + 2 * π / k) = k * x t 2 + 2 * π := by
    field_simp
  rw [h.velocity_x, h.velocity_x, hz, e, sin_add_two_pi]

/-- The electron returns to the same distance from the axis after each period. -/
theorem periodic_x (t : ℝ) :
    x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) 0 = x t 0 := by
  set K := undulatorStrength q m B₀ k with hK
  set T := undulatorPeriodTime γ K k with hT
  have hk := h.wave_pos.ne'
  have hγ := h.gamma_pos.ne'
  have hd : ∀ s, HasDerivAt (fun s => x (s + T) 0 - x s 0) 0 s := fun s => by
    have h1 := (hasDerivAt_pi.1 (h.motion.position (s + T)) 0).comp_add_const s T
    refine (h1.sub (hasDerivAt_pi.1 (h.motion.position s) 0)).congr_deriv ?_
    rw [(h.periodic s).2, sub_self]
  have e := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  rw [zero_add] at e
  refine sub_eq_zero.1 (e.trans (sub_eq_zero.2 ?_))
  -- the displacement in one period, as an integral over `z`
  have hF : ∀ s, HasDerivAt (fun s => x s 0
      - ∫ z in (0 : ℝ)..x s 2, K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹) 0 s := by
    intro s
    have hc : Continuous fun z => K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ :=
      (by fun_prop : Continuous fun z => K * sin (k * z) / γ).mul
        (continuous_inv_axialSpeed h.passes)
    have hz := hasDerivAt_pi.1 (h.motion.position s) 2
    refine ((hasDerivAt_pi.1 (h.motion.position s) 0).sub
      ((hc.integral_hasStrictDerivAt 0 (x s 2)).hasDerivAt.comp s hz)).congr_deriv ?_
    rw [h.velocity_z, ← h.velocity_x, mul_div_cancel_left₀ _ hγ, inv_mul_cancel_right₀
      (sqrt_pos.2 (axialSpeedSq_pos h.passes _)).ne', sub_self]
  have e' := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) T 0
  have hz : x T 2 = 2 * π / k := by
    have := (h.periodic 0).1
    rwa [zero_add, h.start, zero_add] at this
  have hzero : ∫ z in (0 : ℝ)..2 * π / k,
      K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ = 0 := by
    set g := fun z => K * sin (k * z) / γ * (√(axialSpeedSq γ K k z))⁻¹ with hg
    have hodd : ∀ z, g (2 * π / k - z) = -g z := fun z => by
      have e : k * (2 * π / k - z) = 2 * π - k * z := by
        field_simp
      simp only [hg, axialSpeedSq, e, sin_two_pi_sub]
      rw [neg_sq]
      ring
    have h1 := intervalIntegral.integral_comp_sub_left g (a := 0) (b := 2 * π / k) (2 * π / k)
    simp only [sub_self, sub_zero, hodd, intervalIntegral.integral_neg] at h1
    linarith
  rw [hz, h.start, hzero, intervalIntegral.integral_same, sub_zero, sub_zero] at e'
  exact e'

/-- The electron stays in its plane. -/
theorem position_y (t s : ℝ) : x t 1 = x s 1 := by
  have hd : ∀ s, HasDerivAt (fun s => x s 1) 0 s := fun s => by
    have h1 := hasDerivAt_pi.1 (h.motion.position s) 1
    rwa [h.velocity_y] at h1
  exact is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t s

/-- **Retardation**: the wave that leaves the next period in the direction `n` arrives later by
`T - λ n_z`, for every `n`, since the electron returns to the same place across the axis. -/
theorem retardation (n : Space) (t : ℝ) :
    (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k
        - n ⬝ᵥ x (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k))
      - (t - n ⬝ᵥ x t)
      = undulatorPeriodTime γ (undulatorStrength q m B₀ k) k - 2 * π / k * n 2 := by
  simp only [dotProduct, Fin.sum_univ_three, h.periodic_x, (h.periodic t).1,
    h.position_y (t + undulatorPeriodTime γ (undulatorStrength q m B₀ k) k) t]
  ring

end IsUndulatorPassage

/-! ### The spectrum -/

open PhysicsMath.Optics.Interference

/-- `N ≥ 2` periods radiate with the greatest intensity `N²` exactly at the angular frequencies
`ω` with `ω (T - λ cos θ) = 2πn`: the wavelengths `(T - λ cos θ)/n`. -/
theorem undulator_maxima {N : ℕ} (hN : 2 ≤ N) (ω T l θ : ℝ) :
    Complex.normSq (gratingSum N (ω * (T - l * cos θ))) = (N : ℝ) ^ 2 ↔
      ∃ n : ℤ, ω * (T - l * cos θ) = 2 * π * n :=
  normSq_gratingSum_eq_sq_iff hN _

/-- The intensity `sin²(πNx)/sin²(πx)` at `x = ω(T - λ cos θ)/2π`. -/
theorem undulator_intensity (N : ℕ) {x : ℝ} (hx : sin (π * x) ≠ 0) :
    Complex.normSq (gratingSum N (2 * π * x)) = sin (π * N * x) ^ 2 / sin (π * x) ^ 2 := by
  have e : 2 * π * x / 2 = π * x := by ring
  rw [normSq_gratingSum N (e.symm ▸ hx), e,
    show (N : ℝ) * (2 * π * x) / 2 = π * N * x by ring]

/-- **The width of a line**: the intensity vanishes at `x = n ± 1/N`. -/
theorem undulator_zero {N : ℕ} (hN : 2 ≤ N) (n : ℤ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    gratingSum N (2 * π * (n + s / N)) = 0 := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have e : 2 * π * ((n : ℝ) + s / N) = 2 * π * ((n * N + s : ℤ) : ℝ) / N := by
    push_cast
    field_simp
  rw [e]
  refine gratingSum_eq_zero (by omega) fun hd => ?_
  have h1 : (N : ℤ) ∣ s := (Int.dvd_add_right (dvd_mul_left _ _)).1 hd
  have h2 : (N : ℤ) ∣ 1 := by
    rcases hs with rfl | rfl
    · exact h1
    · exact dvd_neg.1 h1
  have := Int.le_of_dvd one_pos h2
  omega

/-! ### The ultrarelativistic limit -/

private theorem inv_sqrt_one_sub_bounds {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    0 ≤ (√(1 - y))⁻¹ - 1 - y / 2 ∧ (√(1 - y))⁻¹ - 1 - y / 2 ≤ y ^ 2 := by
  set s := √(1 - y) with hs
  have hs2 : s ^ 2 = 1 - y := sq_sqrt (by linarith)
  have hs0 : 0 < s := sqrt_pos.2 (by linarith)
  have hs1 : s ≤ 1 := sqrt_le_one.2 (by linarith)
  have hs7 : 7 / 10 ≤ s := by nlinarith
  have hy : y = 1 - s ^ 2 := by linarith
  have e : s⁻¹ - 1 - y / 2 = (s - 1) ^ 2 * (s + 2) / (2 * s) := by
    rw [hy]
    field_simp
    ring
  rw [e, hy]
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity),
    show (1 - s ^ 2) ^ 2 * (2 * s) = (s - 1) ^ 2 * ((1 + s) ^ 2 * (2 * s)) by ring]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  nlinarith [mul_le_mul hs7 hs7 (by norm_num) hs0.le]

private theorem tendsto_sq_mul_periodTime_sub (K : ℝ) (hk : 0 < k) :
    Tendsto (fun γ => γ ^ 2 * (undulatorPeriodTime γ K k - 2 * π / k)) atTop
      (𝓝 (∫ z in (0 : ℝ)..2 * π / k, (1 + K ^ 2 * sin (k * z) ^ 2) / 2)) := by
  set l := 2 * π / k with hl
  have hl0 : 0 ≤ l := by positivity
  set I := ∫ z in (0 : ℝ)..l, (1 + K ^ 2 * sin (k * z) ^ 2) / 2 with hI
  have hb : ∀ᶠ γ in atTop, ‖γ ^ 2 * (undulatorPeriodTime γ K k - l) - I‖
      ≤ (1 + K ^ 2) ^ 2 * l / γ ^ 2 := by
    filter_upwards [eventually_ge_atTop (2 * (1 + K ^ 2)), eventually_ge_atTop 1] with γ h1 h2
    have hγ : 0 < γ := one_pos.trans_le h2
    have hγ2 : 2 * (1 + K ^ 2) ≤ γ ^ 2 := h1.trans (le_self_pow₀ h2 two_ne_zero)
    have hpass : 1 + K ^ 2 < γ ^ 2 := by linarith [sq_nonneg K]
    have hc := continuous_inv_axialSpeed (k := k) hpass
    have e : γ ^ 2 * (undulatorPeriodTime γ K k - l) - I
        = ∫ z in (0 : ℝ)..l, γ ^ 2 * ((√(axialSpeedSq γ K k z))⁻¹ - 1
          - (1 + K ^ 2 * sin (k * z) ^ 2) / γ ^ 2 / 2) := by
      have i1 : IntervalIntegrable (fun z => γ ^ 2 * ((√(axialSpeedSq γ K k z))⁻¹ - 1))
          volume 0 l := (continuous_const.mul (hc.sub continuous_const)).intervalIntegrable _ _
      have i2 : IntervalIntegrable (fun z => (1 + K ^ 2 * sin (k * z) ^ 2) / 2) volume 0 l :=
        (by fun_prop : Continuous fun z => (1 + K ^ 2 * sin (k * z) ^ 2) / 2).intervalIntegrable
          _ _
      have e1 : γ ^ 2 * (undulatorPeriodTime γ K k - l)
          = ∫ z in (0 : ℝ)..l, γ ^ 2 * ((√(axialSpeedSq γ K k z))⁻¹ - 1) := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, undulatorPeriodTime]
      rw [e1, hI, ← intervalIntegral.integral_sub i1 i2]
      refine intervalIntegral.integral_congr fun z _ => ?_
      have := hγ.ne'
      field_simp
    rw [e]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 + K ^ 2) ^ 2 / γ ^ 2)
      fun z _ => ?_).trans_eq ?_
    · set a := 1 + K ^ 2 * sin (k * z) ^ 2 with ha
      have ha0 : 0 ≤ a := by positivity
      have ha1 : a ≤ 1 + K ^ 2 := by
        have := mul_le_of_le_one_right (sq_nonneg K) (sin_sq_le_one (k * z))
        linarith
      have hy : a / γ ^ 2 ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      obtain ⟨b0, b1⟩ := inv_sqrt_one_sub_bounds (div_nonneg ha0 (sq_nonneg γ)) hy
      rw [axialSpeedSq, ← ha, norm_of_nonneg (mul_nonneg (sq_nonneg γ) b0)]
      refine (mul_le_mul_of_nonneg_left b1 (sq_nonneg γ)).trans ?_
      have e : γ ^ 2 * (a / γ ^ 2) ^ 2 = a ^ 2 / γ ^ 2 := by
        have := hγ.ne'
        field_simp
      rw [e]
      gcongr
    · rw [sub_zero, abs_of_nonneg hl0]
      ring
  have h0 : Tendsto (fun γ : ℝ => (1 + K ^ 2) ^ 2 * l / γ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hb h0)

private theorem tendsto_sq_mul_one_sub_cos (ϑ : ℝ) :
    Tendsto (fun γ : ℝ => γ ^ 2 * (1 - cos (ϑ / γ))) atTop (𝓝 (ϑ ^ 2 / 2)) := by
  have hb : ∀ᶠ γ in atTop, ‖γ ^ 2 * (1 - cos (ϑ / γ)) - ϑ ^ 2 / 2‖
      ≤ ϑ ^ 4 * (5 / 96) / γ ^ 2 := by
    filter_upwards [eventually_ge_atTop |ϑ|, eventually_gt_atTop 0] with γ h1 hγ
    have hx : |ϑ / γ| ≤ 1 := by
      rwa [abs_div, abs_of_pos hγ, div_le_one hγ]
    have e : γ ^ 2 * (1 - cos (ϑ / γ)) - ϑ ^ 2 / 2
        = -(γ ^ 2 * (cos (ϑ / γ) - (1 - (ϑ / γ) ^ 2 / 2))) := by
      have := hγ.ne'
      field_simp
      ring
    rw [e, norm_neg, norm_mul, norm_of_nonneg (sq_nonneg γ), norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (cos_bound hx) (sq_nonneg γ)).trans_eq ?_
    rw [Even.pow_abs (by decide)]
    have := hγ.ne'
    field_simp
  have h0 : Tendsto (fun γ : ℝ => ϑ ^ 4 * (5 / 96) / γ ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)
  exact tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' hb h0)

/-- **The wavelength of the undulator**: for `γ → ∞` with `θ = ϑ/γ`,
`γ²(T - λ cos θ)/λ → (1 + K²/2 + ϑ²)/2`. -/
theorem tendsto_undulator_wavelength (K ϑ : ℝ) (hk : 0 < k) :
    Tendsto (fun γ => γ ^ 2 * (undulatorPeriodTime γ K k - 2 * π / k * cos (ϑ / γ))
        / (2 * π / k)) atTop (𝓝 ((1 + K ^ 2 / 2 + ϑ ^ 2) / 2)) := by
  have hk' := hk.ne'
  have hI : ∫ z in (0 : ℝ)..2 * π / k, (1 + K ^ 2 * sin (k * z) ^ 2) / 2
      = 2 * π / k * ((1 + K ^ 2 / 2) / 2) := by
    have h1 : ∫ z in (0 : ℝ)..2 * π / k, sin (k * z) ^ 2 = π / k := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hk', integral_sin_sq,
        mul_zero, mul_div_cancel₀ _ hk', sin_two_pi]
      simp
      ring
    have i1 : IntervalIntegrable (fun z => K ^ 2 * sin (k * z) ^ 2) volume 0 (2 * π / k) :=
      (by fun_prop : Continuous fun z => K ^ 2 * sin (k * z) ^ 2).intervalIntegrable _ _
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add intervalIntegrable_const i1,
      intervalIntegral.integral_const_mul, h1, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one]
    ring
  have h := ((tendsto_sq_mul_periodTime_sub K hk).add
    ((tendsto_sq_mul_one_sub_cos ϑ).const_mul (2 * π / k))).div_const (2 * π / k)
  rw [hI] at h
  have e : (2 * π / k * ((1 + K ^ 2 / 2) / 2) + 2 * π / k * (ϑ ^ 2 / 2)) / (2 * π / k)
      = (1 + K ^ 2 / 2 + ϑ ^ 2) / 2 := by
    have := pi_pos.ne'
    field_simp
  rw [e] at h
  refine h.congr fun γ => ?_
  ring

end PhysicsMath.Electromagnetism.ParticleBeams
