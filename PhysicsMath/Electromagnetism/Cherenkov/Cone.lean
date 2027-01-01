module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# The Cherenkov cone and the light in water

A source moves with the velocity `v` and emits waves of the speed `u`. A point at the distance `ρ`
from the path and the coordinate `ξ` along it, measured from the present position of the source,
has been reached by a wave if `ρ² + (ξ + vτ)² = (uτ)²` for a time `τ ≥ 0` before now. For `v > u`
these points fill the cone behind the source with the half angle `arcsin(u/v)`; for light in a
medium `u = 1/n`.

For water (`n = 1.33`) and `v = 0.95` the Cherenkov angle is between `37°` and `38.5°`, and there
are between `170` and `200` photons per centimetre of path with wavelengths from `400` to
`700` nm.

## Physical assumptions
- Spherical wave fronts of constant speed (a medium without dispersion).
- The number of photons is the energy of the formula of Frank and Tamm (`Outgoing.lean`) divided
  by `ħω` (an input of quantum theory; `ħ = c = 1`), with the fine structure constant
  `q²/4π = 1/137.036` and a constant index in the visible range.

## Main results
- `reached_iff`, `tan_arcsin_div`
- `photonsPerLength_eq`, `water_angle`, `water_photons`

## References
- P. A. Čerenkov, *Visible Radiation Produced by Electrons Moving in a Medium with Velocities
  Exceeding that of Light*, Phys. Rev. **52**, 378 (1937), doi 10.1103/PhysRev.52.378
-/

@[expose] public section

open MeasureTheory Real

namespace PhysicsMath.Electromagnetism.Cherenkov

variable {u v ρ ξ : ℝ}

/-- **The cone of the wave fronts**: a source faster than its waves has reached exactly the points
behind it with `ρ² (v² - u²) ≤ u² ξ²`. -/
theorem reached_iff (hu : 0 < u) (huv : u < v) :
    (∃ τ, 0 ≤ τ ∧ ρ ^ 2 + (ξ + v * τ) ^ 2 = (u * τ) ^ 2)
      ↔ ξ ≤ 0 ∧ ρ ^ 2 * (v ^ 2 - u ^ 2) ≤ u ^ 2 * ξ ^ 2 := by
  have hv : 0 < v := hu.trans huv
  set A : ℝ := v ^ 2 - u ^ 2 with hA
  have hA0 : 0 < A := sub_pos.2 (pow_lt_pow_left₀ huv hu.le two_ne_zero)
  have hquad : ∀ τ, ρ ^ 2 + (ξ + v * τ) ^ 2 = (u * τ) ^ 2
      ↔ (A * τ + v * ξ) ^ 2 = u ^ 2 * ξ ^ 2 - ρ ^ 2 * A := by
    intro τ
    have e : (A * τ + v * ξ) ^ 2 - (u ^ 2 * ξ ^ 2 - ρ ^ 2 * A)
        = A * (ρ ^ 2 + (ξ + v * τ) ^ 2 - (u * τ) ^ 2) := by
      rw [hA]
      ring
    rw [← sub_eq_zero, ← sub_eq_zero (a := (A * τ + v * ξ) ^ 2), e, mul_eq_zero,
      or_iff_right hA0.ne']
  constructor
  · rintro ⟨τ, hτ, h⟩
    have hD := (hquad τ).1 h
    refine ⟨not_lt.1 fun hξ => ?_, by linarith [sq_nonneg (A * τ + v * ξ)]⟩
    have h1 : (u * τ) ^ 2 ≤ (v * τ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hu.le hτ) (mul_le_mul_of_nonneg_right huv.le hτ) 2
    have h2 : (v * τ) ^ 2 < (ξ + v * τ) ^ 2 :=
      pow_lt_pow_left₀ (lt_add_of_pos_left _ hξ) (mul_nonneg hv.le hτ) two_ne_zero
    linarith [sq_nonneg ρ]
  · rintro ⟨hξ, h⟩
    set D : ℝ := u ^ 2 * ξ ^ 2 - ρ ^ 2 * A with hD
    have hD0 : 0 ≤ D := sub_nonneg.2 h
    refine ⟨(√D - v * ξ) / A, div_nonneg ?_ hA0.le, (hquad _).2 ?_⟩
    · exact sub_nonneg.2 ((mul_nonpos_of_nonneg_of_nonpos hv.le hξ).trans (sqrt_nonneg _))
    · rw [mul_div_cancel₀ _ hA0.ne', sub_add_cancel, sq_sqrt hD0]

/-- The half angle `arcsin(u/v)` of the cone has `tan α = u/√(v² - u²)`, so that the condition of
`reached_iff` reads `ρ ≤ |ξ| tan α`. -/
theorem tan_arcsin_div (hu : 0 < u) (huv : u < v) :
    tan (arcsin (u / v)) = u / √(v ^ 2 - u ^ 2) := by
  have hv : 0 < v := hu.trans huv
  have h1 : 1 - (u / v) ^ 2 = (v ^ 2 - u ^ 2) / v ^ 2 := by
    have := hv.ne'
    field_simp
  rw [tan_arcsin, h1, sqrt_div' _ (sq_nonneg v), sqrt_sq hv.le]
  have : √(v ^ 2 - u ^ 2) ≠ 0 :=
    (sqrt_pos.2 (sub_pos.2 (pow_lt_pow_left₀ huv hu.le two_ne_zero))).ne'
  have := hv.ne'
  field_simp

/-- Bounds for the cosine from the double angle and the fourth order bound at half the angle. -/
private theorem cos_two_mul_bounds {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1) :
    2 * (1 - y ^ 2 / 2 - y ^ 4 * (5 / 96)) ^ 2 - 1 ≤ cos (2 * y) ∧
      cos (2 * y) ≤ 2 * (1 - y ^ 2 / 2 + y ^ 4 * (5 / 96)) ^ 2 - 1 := by
  have hb := cos_bound (x := y) (by rwa [abs_of_nonneg hy0])
  rw [abs_of_nonneg hy0] at hb
  obtain ⟨h1, h2⟩ := abs_le.1 hb
  have h3 : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy
  have h4 : y ^ 4 ≤ 1 := pow_le_one₀ hy0 hy
  have h5 : 0 ≤ 1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) := by linarith
  have h6 : 1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) ≤ cos y := by linarith
  have h7 : cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96) := by linarith
  rw [cos_two_mul]
  constructor
  · linarith [pow_le_pow_left₀ h5 h6 2]
  · linarith [pow_le_pow_left₀ (h5.trans h6) h7 2]

/-- **The Cherenkov angle in water** at `v = 0.95` lies between `37°` and `38.5°`. -/
theorem water_angle :
    37 * π / 180 < arccos (1 / (1.33 * 0.95)) ∧
      arccos (1 / (1.33 * 0.95)) < 38.5 * π / 180 := by
  have hp1 : (31415 : ℝ) / 10000 < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have hp2 : π < 31416 / 10000 := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = 1 / (1.33 * 0.95) := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : 0.7914 < x := by rw [hx]; norm_num
  have hx2 : x < 0.7915 := by rw [hx]; norm_num
  have hxm : x ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- it suffices to compare cosines
  have key : ∀ θ, 0 ≤ θ → θ ≤ π → (x < cos θ → θ < arccos x) ∧ (cos θ < x → arccos x < θ) := by
    intro θ h0 hπ
    constructor
    · intro h
      have := strictAntiOn_arccos hxm ⟨neg_one_le_cos θ, cos_le_one θ⟩ h
      rwa [arccos_cos h0 hπ] at this
    · intro h
      have := strictAntiOn_arccos ⟨neg_one_le_cos θ, cos_le_one θ⟩ hxm h
      rwa [arccos_cos h0 hπ] at this
  constructor
  · refine (key (37 * π / 180) (by positivity) (by linarith)).1 (hx2.trans_le (le_of_lt ?_))
    set y : ℝ := 37 * π / 360 with hy
    have e : 37 * π / 180 = 2 * y := by rw [hy]; ring
    have hyl : 0.3228 < y := by rw [hy]; linarith
    have hyu : y < 0.323 := by rw [hy]; linarith
    have h := (cos_two_mul_bounds (y := y) (by linarith) (by linarith)).1
    rw [e]
    refine lt_of_lt_of_le ?_ h
    have h2 : y ^ 2 ≤ 0.323 ^ 2 := pow_le_pow_left₀ (by linarith) hyu.le 2
    have h4 : y ^ 4 ≤ 0.323 ^ 4 := pow_le_pow_left₀ (by linarith) hyu.le 4
    have h5 : (0.9472 : ℝ) ≤ 1 - y ^ 2 / 2 - y ^ 4 * (5 / 96) := by
      norm_num at h2 h4 ⊢
      linarith
    have h6 := pow_le_pow_left₀ (by norm_num) h5 2
    norm_num at h6 ⊢
    linarith
  · refine (key (38.5 * π / 180) (by positivity) (by linarith)).2 (lt_trans ?_ hx1)
    set y : ℝ := 38.5 * π / 360 with hy
    have e : 38.5 * π / 180 = 2 * y := by rw [hy]; ring
    have hyl : 0.3359 < y := by rw [hy]; linarith
    have hyu : y < 0.3361 := by rw [hy]; linarith
    have h := (cos_two_mul_bounds (y := y) (by linarith) (by linarith)).2
    rw [e]
    refine lt_of_le_of_lt h ?_
    have h2 : (0.3359 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hyl.le 2
    have h4 : y ^ 4 ≤ 0.3361 ^ 4 := pow_le_pow_left₀ (by linarith) hyu.le 4
    have h5 : 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96) ≤ 0.9443 := by
      norm_num at h2 h4 ⊢
      linarith
    have h0 : (0 : ℝ) ≤ 1 - y ^ 2 / 2 + y ^ 4 * (5 / 96) := by
      have h3 : y ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
      have := pow_nonneg (show (0 : ℝ) ≤ y by linarith) 4
      linarith
    have h6 := pow_le_pow_left₀ h0 h5 2
    norm_num at h6 ⊢
    linarith

/-- The number of photons per length of the path with frequencies between `ω₁` and `ω₂`, for a
constant index: the integral of the energy of Frank and Tamm per frequency, divided by the energy
`ω` of a photon (`ħ = c = 1`). -/
noncomputable def photonsPerLength (q v n ω₁ ω₂ : ℝ) : ℝ :=
  ∫ ω in ω₁..ω₂, q ^ 2 / (4 * π) * ω * (1 - 1 / (v ^ 2 * n ^ 2)) / ω

/-- The number of photons is proportional to the width of the band. -/
theorem photonsPerLength_eq (q v n ω₁ ω₂ : ℝ) :
    photonsPerLength q v n ω₁ ω₂
      = q ^ 2 / (4 * π) * (1 - 1 / (v ^ 2 * n ^ 2)) * (ω₂ - ω₁) := by
  have h : ∫ ω in ω₁..ω₂, q ^ 2 / (4 * π) * ω * (1 - 1 / (v ^ 2 * n ^ 2)) / ω
      = ∫ _ in ω₁..ω₂, q ^ 2 / (4 * π) * (1 - 1 / (v ^ 2 * n ^ 2)) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [volume.ae_ne (0 : ℝ)] with ω hω _
    field_simp
  rw [photonsPerLength, h, intervalIntegral.integral_const, smul_eq_mul, mul_comm]

/-- **The photons of the visible light in water**: with `q²/4π = 1/137.036`, `n = 1.33` and
`v = 0.95` there are between `170` and `200` photons per centimetre with wavelengths between `400`
and `700` nm (`ω = 2π/λ`, lengths in centimetres). -/
theorem water_photons {q : ℝ} (hq : q ^ 2 / (4 * π) = 1 / 137.036) :
    170 < photonsPerLength q 0.95 1.33 (2 * π / 7e-5) (2 * π / 4e-5) ∧
      photonsPerLength q 0.95 1.33 (2 * π / 7e-5) (2 * π / 4e-5) < 200 := by
  rw [photonsPerLength_eq, hq]
  have hp1 : (31415 : ℝ) / 10000 < π := lt_of_eq_of_lt (by norm_num) pi_gt_d4
  have hp2 : π < 31416 / 10000 := lt_of_lt_of_eq pi_lt_d4 (by norm_num)
  have e : 1 / 137.036 * (1 - 1 / (0.95 ^ 2 * 1.33 ^ 2)) * (2 * π / 4e-5 - 2 * π / 7e-5)
      = (1 / 137.036 * (1 - 1 / (0.95 ^ 2 * 1.33 ^ 2)) * (2 / 4e-5 - 2 / 7e-5)) * π := by ring
  have h1 : (58.4 : ℝ) < 1 / 137.036 * (1 - 1 / (0.95 ^ 2 * 1.33 ^ 2)) * (2 / 4e-5 - 2 / 7e-5) := by
    norm_num
  have h2 : 1 / 137.036 * (1 - 1 / (0.95 ^ 2 * 1.33 ^ 2)) * (2 / 4e-5 - 2 / 7e-5) < (58.5 : ℝ) := by
    norm_num
  rw [e]
  set c : ℝ := 1 / 137.036 * (1 - 1 / (0.95 ^ 2 * 1.33 ^ 2)) * (2 / 4e-5 - 2 / 7e-5)
  have h3 : 58.4 * 3.14 ≤ c * π :=
    mul_le_mul h1.le (by linarith) (by norm_num) (le_trans (by norm_num) h1.le)
  have h4 : c * π ≤ 58.5 * 3.15 := mul_le_mul h2.le (by linarith) pi_pos.le (by norm_num)
  exact ⟨lt_of_lt_of_le (by norm_num) h3, lt_of_le_of_lt h4 (by norm_num)⟩

end PhysicsMath.Electromagnetism.Cherenkov
