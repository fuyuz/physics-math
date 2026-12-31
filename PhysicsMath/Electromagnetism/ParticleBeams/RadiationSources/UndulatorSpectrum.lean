module

public import PhysicsMath.Electromagnetism.ParticleBeams.RadiationSources.Undulator
public import PhysicsMath.Optics.Interference.Grating

/-!
# The spectrum of an undulator

Waves from successive periods of an undulator add up in the direction `θ` for the wavelengths
`(T - λ cos θ)/n`, `T` the time of flight through one period (`Undulator.lean`); `N` periods give
the intensity `sin²(πNx)/sin²(πx)`, lines of the relative width `1/N`. For large `γ` and
`θ = ϑ/γ`, `γ²(T - λ cos θ)/λ → (1 + K²/2 + ϑ²)/2`.

## Physical assumptions
- Input that describes the system: each period sends the same wave, retarded in time, so the
  amplitudes form the sum of a grating.

Units with `c = 1`.

## Main results
- `undulator_maxima`, `undulator_intensity`, `undulator_zero`
- `tendsto_undulator_wavelength`

## Not covered
The angular distribution of each harmonic, the radiated power.

## References
- H. Motz, *Applications of the radiation from fast electron beams*, J. Appl. Phys. **22**, 527
  (1951), doi 10.1063/1.1700002
-/

@[expose] public section

open Real Filter MeasureTheory Set PhysicsMath.Optics.Interference
open scoped Topology

namespace PhysicsMath.Electromagnetism.ParticleBeams

variable {γ K k : ℝ}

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
