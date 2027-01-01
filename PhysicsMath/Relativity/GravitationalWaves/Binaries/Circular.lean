module

public import Mathlib.Analysis.Real.Pi.Bounds
public import PhysicsMath.Relativity.GravitationalWaves.Binaries.PointMasses
public import PhysicsMath.Relativity.GravitationalWaves.Emission.RigidBody

/-!
# A binary on a circle

Two masses `m₁`, `m₂` on circles about their centre of mass, at the distance `a` from each other,
with `ω² = G M/a³`, `M = m₁ + m₂`, radiate the power
`P = (32/5)(G⁴/c⁵) m₁² m₂² M/a⁵`. An observer whose line of sight has the angle `ι` with the axis of
the orbit sees the two polarizations
`h₊ = (A/r) (1 + cos² ι)/2 · cos 2(ωt - φ₀)`, `h_× = (A/r) cos ι sin 2(ωt - φ₀)` with
`A = 4 G μ ω² a²/c⁴`: circular polarization along the axis, linear polarization in the plane.
The sign is that of the signature `(+,-,-,-)`, opposite to that of most textbooks.

## Physical assumptions
- Newton's motion of the two bodies (`Binaries/PointMasses.lean`).
- **The quadrupole formula for a self-gravitating system**: the bodies are bound by their own
  gravity, for which the flat conservation law `∂_μ T^μν = 0` of the matter does not hold, so the
  formula is not derived for them. That the formula with the mass quadrupole is still the leading
  term (Landau and Lifshitz; Peters and Mathews) is an assumption here.
- Isaacson's average for the energy of the waves (`Emission/Quadrupole.lean`).

The masses, `G`, `c` and the radius of the orbit are inputs.

## Main definitions
- `circleOrbit a ω`, `circularPower G c m₁ m₂ a`, `waveAmplitude G c μ ω a`
- `lineOfSight ι φ₀`, `thetaVector`, `phiVector`, `plusComponent`, `crossComponent`

## Main results
- `quadrupolePower_circle`, `quadrupolePower_circle_eq_circularPower`
- `plusComponent_circle`, `crossComponent_circle`
- `circularPower_earth_sun_mem`, `waveAmplitude_blackHoles_mem`

## References
- P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, Phys.
  Rev. **131**, 435 (1963)
- B. P. Abbott et al., *Observation of Gravitational Waves from a Binary Black Hole Merger*,
  Phys. Rev. Lett. **116**, 061102 (2016)
- E. Tiesinga, P. J. Mohr, D. B. Newell, B. N. Taylor, *CODATA recommended values of the
  fundamental physical constants: 2018*, Rev. Mod. Phys. **93**, 025010 (2021) (`G`)
- International Astronomical Union, Resolution B2 (2012): the astronomical unit
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Kepler
open scoped Real

namespace PhysicsMath.Relativity.GravitationalWaves

/-! ### The orbit -/

private theorem isEllipseData_circle {a Ω : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) :
    IsEllipseData a 0 Ω (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) where
  a_pos := ha
  e_nonneg := le_rfl
  e_lt_one := one_pos
  ω_pos := hΩ
  norm_P := by simp
  norm_Q := by simp
  inner_PQ := by simp [EuclideanSpace.inner_single_left]

/-- The relative position on a circle of radius `a` with the angular velocity `Ω`. -/
noncomputable def circleOrbit (a Ω t : ℝ) : Fin 3 → ℝ :=
  ![a * Real.cos (Ω * t), a * Real.sin (Ω * t), 0]

/-- The velocity on the circle. -/
noncomputable def circleVelocity (a Ω t : ℝ) : Fin 3 → ℝ :=
  ![-(a * Ω * Real.sin (Ω * t)), a * Ω * Real.cos (Ω * t), 0]

/-- The circle is Kepler's ellipse with the eccentricity `0`. -/
theorem circleOrbit_eq_ellipseOrbit (a Ω : ℝ) :
    circleOrbit a Ω = ellipseOrbit a 0 Ω 0 (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ)) := by
  funext t i
  have h : eccentricAnomaly 0 (Ω * (t - 0)) = Ω * t :=
    eccentricAnomaly_eq (by simp) (by simp)
  simp only [ellipseOrbit, ellipsePosition, h]
  fin_cases i <;> simp [circleOrbit]

/-- A circle with `Ω² a³ = k` is a Kepler motion. -/
theorem isKeplerMotion_circle {a Ω k : ℝ} (ha : 0 < a) (hΩ : 0 < Ω) (h3 : Ω ^ 2 * a ^ 3 = k) :
    IsKeplerMotion k (circleOrbit a Ω) (circleVelocity a Ω) := by
  have h := isKeplerMotion_ellipse (isEllipseData_circle ha hΩ) 0
  rw [h3, ← circleOrbit_eq_ellipseOrbit] at h
  have hv : ellipseOrbitVelocity a 0 Ω 0 (EuclideanSpace.single 0 (1 : ℝ))
      (EuclideanSpace.single 1 (1 : ℝ))
      = circleVelocity a Ω := by
    funext t i
    have e : eccentricAnomaly 0 (Ω * (t - 0)) = Ω * t :=
      eccentricAnomaly_eq (by simp) (by simp)
    simp only [ellipseOrbitVelocity, ellipseVelocity, e]
    fin_cases i <;> simp [circleVelocity]
  rwa [hv] at h

/-- The second moment of the circular orbit is that of a rotating body with the principal moments
`μ a²` and `0`. -/
theorem pointMoment_circle (μ a Ω t : ℝ) :
    pointMoment μ (circleOrbit a Ω) t = rotatingMoment (μ * a ^ 2) 0 0 Ω t := by
  have h2 : 2 * Ω * t = 2 * (Ω * t) := by ring
  have hp := Real.sin_sq_add_cos_sq (Ω * t)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pointMoment, circleOrbit, rotatingMoment, h2, Real.cos_two_mul, Real.sin_two_mul] <;>
    first
      | ring1
      | linear_combination μ * a ^ 2 * hp

/-! ### The power -/

/-- The power `(32/5)(G⁴/c⁵) m₁² m₂² M/a⁵` of a circular binary. -/
noncomputable def circularPower (G c m₁ m₂ a : ℝ) : ℝ :=
  32 / 5 * (G ^ 4 / c ^ 5) * (m₁ ^ 2 * m₂ ^ 2 * (m₁ + m₂)) / a ^ 5

/-- **The power of a circular orbit**: `P = (32/5)(G/c⁵) μ² a⁴ Ω⁶`. -/
theorem quadrupolePower_circle (G c μ a Ω t : ℝ) :
    quadrupolePower G c (pointMoment μ (circleOrbit a Ω)) t
      = 32 / 5 * (G / c ^ 5) * μ ^ 2 * a ^ 4 * Ω ^ 6 := by
  have h : pointMoment μ (circleOrbit a Ω) = rotatingMoment (μ * a ^ 2) 0 0 Ω :=
    funext fun s => pointMoment_circle μ a Ω s
  rw [h, quadrupolePower_rotatingMoment]
  ring

/-- **The power of a circular binary**: with `Ω² = G M/a³`,
`P = (32/5)(G⁴/c⁵) m₁² m₂² M/a⁵`. -/
theorem quadrupolePower_circle_eq_circularPower {G c m₁ m₂ a Ω : ℝ} (hM : m₁ + m₂ ≠ 0)
    (ha : a ≠ 0) (h3 : Ω ^ 2 * a ^ 3 = G * (m₁ + m₂)) (t : ℝ) :
    quadrupolePower G c (pointMoment (m₁ * m₂ / (m₁ + m₂)) (circleOrbit a Ω)) t
      = circularPower G c m₁ m₂ a := by
  have hΩ : Ω ^ 2 = G * (m₁ + m₂) / a ^ 3 := by
    rw [← h3]
    field_simp
  rw [quadrupolePower_circle, circularPower, show Ω ^ 6 = (Ω ^ 2) ^ 3 by ring, hΩ]
  field_simp

/-! ### The polarizations -/

/-- The direction of the line of sight: angle `ι` with the axis of the orbit, azimuth `φ₀`. -/
noncomputable def lineOfSight (ι φ₀ : ℝ) : Fin 3 → ℝ :=
  ![Real.sin ι * Real.cos φ₀, Real.sin ι * Real.sin φ₀, Real.cos ι]

/-- The unit vector orthogonal to the line of sight in the direction of growing `ι`. -/
noncomputable def thetaVector (ι φ₀ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos ι * Real.cos φ₀, Real.cos ι * Real.sin φ₀, -Real.sin ι]

/-- The unit vector orthogonal to the line of sight in the direction of growing azimuth. -/
noncomputable def phiVector (φ₀ : ℝ) : Fin 3 → ℝ :=
  ![-Real.sin φ₀, Real.cos φ₀, 0]

/-- The plus polarization `(H_θθ - H_φφ)/2` of a transverse field `H`. -/
noncomputable def plusComponent (ι φ₀ : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (thetaVector ι φ₀ ⬝ᵥ (H *ᵥ thetaVector ι φ₀) - phiVector φ₀ ⬝ᵥ (H *ᵥ phiVector φ₀)) / 2

/-- The cross polarization `H_θφ` of a transverse field `H`. -/
noncomputable def crossComponent (ι φ₀ : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  thetaVector ι φ₀ ⬝ᵥ (H *ᵥ phiVector φ₀)

/-- The amplitude `4 G μ Ω² a²/c⁴` of the wave, times the distance. -/
noncomputable def waveAmplitude (G c μ Ω a : ℝ) : ℝ :=
  4 * G * μ * Ω ^ 2 * a ^ 2 / c ^ 4

theorem lineOfSight_dotProduct_self (ι φ₀ : ℝ) : lineOfSight ι φ₀ ⬝ᵥ lineOfSight ι φ₀ = 1 := by
  simp only [lineOfSight, dotProduct, Fin.sum_univ_three, cons_val]
  linear_combination Real.sin ι ^ 2 * Real.sin_sq_add_cos_sq φ₀ + Real.sin_sq_add_cos_sq ι

/-- The far field of the circular orbit is the projection of a matrix that turns with twice the
angular velocity. -/
private theorem momentFarField_circle {G c : ℝ} (hc : c ≠ 0) (μ a Ω t : ℝ) (n : Fin 3 → ℝ) :
    momentFarField (8 * π * G / c ^ 4)
        (fun u => c ^ 2 • pointMoment μ (circleOrbit a Ω) (u / c)) n (c * t)
      = transverseProjection n (waveAmplitude G c μ Ω a •
          !![Real.cos (2 * Ω * t), Real.sin (2 * Ω * t), 0;
            Real.sin (2 * Ω * t), -Real.cos (2 * Ω * t), 0; 0, 0, 0]) := by
  have h : pointMoment μ (circleOrbit a Ω) = rotatingMoment (μ * a ^ 2) 0 0 Ω :=
    funext fun s => pointMoment_circle μ a Ω s
  have h2 : ∀ i j : Fin 3, iteratedDeriv 2
        (fun u => (c ^ 2 • rotatingMoment (μ * a ^ 2) 0 0 Ω (u / c)) i j) (c * t)
      = iteratedDeriv 2 (fun s => rotatingMoment (μ * a ^ 2) 0 0 Ω s i j) t := by
    intro i j
    have e : (fun u => (c ^ 2 • rotatingMoment (μ * a ^ 2) 0 0 Ω (u / c)) i j)
        = fun u => c ^ 2 * (fun s => rotatingMoment (μ * a ^ 2) 0 0 Ω s i j) (c⁻¹ * u) := by
      funext u
      rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    have hf : ContDiff ℝ 2 fun s => rotatingMoment (μ * a ^ 2) 0 0 Ω s i j :=
      contDiff_infty.1 (contDiff_rotatingMoment _ _ _ _ i j) 2
    rw [e, iteratedDeriv_const_mul_field, iteratedDeriv_comp_const_mul hf]
    simp only [inv_mul_cancel_left₀ hc]
    field_simp
  rw [momentFarField]
  refine congrArg (transverseProjection n) ?_
  ext i j
  rw [Matrix.of_apply, h, h2, iteratedDeriv_two_rotatingMoment, waveAmplitude]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- A transverse vector does not see the trace part of the projection. -/
private theorem dotProduct_transverseProjection {n v w : Fin 3 → ℝ} (hv : v ⬝ᵥ n = 0)
    (hw : w ⬝ᵥ n = 0) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    v ⬝ᵥ (transverseProjection n M *ᵥ w)
      = v ⬝ᵥ (M *ᵥ w) - (planeProjection n * M).trace / 2 * (v ⬝ᵥ w) := by
  have hP : ∀ u : Fin 3 → ℝ, u ⬝ᵥ n = 0 → planeProjection n *ᵥ u = u := fun u hu => by
    rw [planeProjection, sub_mulVec, one_mulVec, vecMulVec_mulVec, dotProduct_comm, hu,
      MulOpposite.op_zero, zero_smul, sub_zero]
  have hvP : v ᵥ* planeProjection n = v := by
    rw [← mulVec_transpose, (planeProjection_isSymm n).eq, hP v hv]
  rw [transverseProjection, sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, hP w hw,
    ← mulVec_mulVec, ← mulVec_mulVec, hP w hw, dotProduct_mulVec, hvP, smul_eq_mul]

private theorem thetaVector_dot (ι φ₀ : ℝ) : thetaVector ι φ₀ ⬝ᵥ lineOfSight ι φ₀ = 0 := by
  simp only [thetaVector, lineOfSight, dotProduct, Fin.sum_univ_three, cons_val]
  linear_combination Real.sin ι * Real.cos ι * Real.sin_sq_add_cos_sq φ₀

private theorem phiVector_dot (ι φ₀ : ℝ) : phiVector φ₀ ⬝ᵥ lineOfSight ι φ₀ = 0 := by
  simp only [phiVector, lineOfSight, dotProduct, Fin.sum_univ_three, cons_val]
  ring

/-- **The plus polarization** of a circular binary, at the distance `r` and the retarded time `t`
(multiplied by `r`): `A (1 + cos² ι)/2 · cos 2(Ω t - φ₀)`. -/
theorem plusComponent_circle {G c : ℝ} (hc : c ≠ 0) (μ a Ω t ι φ₀ : ℝ) :
    plusComponent ι φ₀ (momentFarField (8 * π * G / c ^ 4)
        (fun u => c ^ 2 • pointMoment μ (circleOrbit a Ω) (u / c)) (lineOfSight ι φ₀) (c * t))
      = waveAmplitude G c μ Ω a * ((1 + Real.cos ι ^ 2) / 2) * Real.cos (2 * (Ω * t - φ₀)) := by
  have e1 : thetaVector ι φ₀ ⬝ᵥ thetaVector ι φ₀ = 1 := by
    simp only [thetaVector, dotProduct, Fin.sum_univ_three, cons_val]
    linear_combination Real.cos ι ^ 2 * Real.sin_sq_add_cos_sq φ₀ + Real.sin_sq_add_cos_sq ι
  have e2 : phiVector φ₀ ⬝ᵥ phiVector φ₀ = 1 := by
    simp only [phiVector, dotProduct, Fin.sum_univ_three, cons_val]
    linear_combination Real.sin_sq_add_cos_sq φ₀
  have h : 2 * (Ω * t - φ₀) = 2 * Ω * t - 2 * φ₀ := by ring
  rw [momentFarField_circle hc, plusComponent,
    dotProduct_transverseProjection (thetaVector_dot ι φ₀) (thetaVector_dot ι φ₀),
    dotProduct_transverseProjection (phiVector_dot ι φ₀) (phiVector_dot ι φ₀), e1, e2, h,
    Real.cos_sub, Real.cos_two_mul' φ₀, Real.sin_two_mul φ₀]
  simp [thetaVector, phiVector, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-- **The cross polarization** of a circular binary (multiplied by the distance):
`A cos ι sin 2(Ω t - φ₀)`. -/
theorem crossComponent_circle {G c : ℝ} (hc : c ≠ 0) (μ a Ω t ι φ₀ : ℝ) :
    crossComponent ι φ₀ (momentFarField (8 * π * G / c ^ 4)
        (fun u => c ^ 2 • pointMoment μ (circleOrbit a Ω) (u / c)) (lineOfSight ι φ₀) (c * t))
      = waveAmplitude G c μ Ω a * Real.cos ι * Real.sin (2 * (Ω * t - φ₀)) := by
  have e : thetaVector ι φ₀ ⬝ᵥ phiVector φ₀ = 0 := by
    simp only [thetaVector, phiVector, dotProduct, Fin.sum_univ_three, cons_val]
    ring
  have h : 2 * (Ω * t - φ₀) = 2 * Ω * t - 2 * φ₀ := by ring
  rw [momentFarField_circle hc, crossComponent,
    dotProduct_transverseProjection (thetaVector_dot ι φ₀) (phiVector_dot ι φ₀), e, h,
    Real.sin_sub, Real.cos_two_mul' φ₀, Real.sin_two_mul φ₀]
  simp [thetaVector, phiVector, mulVec, dotProduct, Fin.sum_univ_three]
  ring

/-! ### Numbers -/

/-- **The earth and the sun** radiate between `190` and `200` watts. In SI units:
`G = 6.6743·10⁻¹¹`, `c = 299792458`, the masses `1.98841·10³⁰` and `5.9722·10²⁴`, and the distance
of one astronomical unit `149597870700`. -/
theorem circularPower_earth_sun_mem :
    circularPower 6.6743e-11 299792458 1.98841e30 5.9722e24 149597870700 ∈ Set.Ioo 190 200 := by
  unfold circularPower
  constructor <;> norm_num

/-- **Two black holes** of `36` and `29` solar masses (`1.98841·10³⁰` kg) at the distance of
`410` Mpc (`1 Mpc = 3.0857·10²²` m) on a circle with the orbital angular frequency `2π·75 /s`: the
amplitude of the wave lies between `2·10⁻²¹` and `2.3·10⁻²¹`. -/
theorem waveAmplitude_blackHoles_mem {a : ℝ} (ha : 0 < a)
    (h3 : (2 * π * 75) ^ 2 * a ^ 3 = 6.6743e-11 * ((36 + 29) * 1.98841e30)) :
    waveAmplitude 6.6743e-11 299792458
        ((36 * 1.98841e30) * (29 * 1.98841e30) / ((36 + 29) * 1.98841e30)) (2 * π * 75) a
      / (410 * 3.0857e22) ∈ Set.Ioo 2e-21 2.3e-21 := by
  have hπ1 := Real.pi_gt_d4
  have hπ2 := Real.pi_lt_d4
  have hπ0 := Real.pi_pos
  have hs1 : (3.1415 : ℝ) ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (by norm_num) hπ1.le 2
  have hs2 : π ^ 2 ≤ (3.1416 : ℝ) ^ 2 := pow_le_pow_left₀ hπ0.le hπ2.le 2
  have e : (2 * π * 75) ^ 2 = 22500 * π ^ 2 := by ring
  -- bounds for the radius of the orbit
  have hlo : 338000 ≤ a := by
    by_contra hlt
    have h1 : a ^ 3 ≤ 338000 ^ 3 := pow_le_pow_left₀ ha.le (not_le.1 hlt).le 3
    have h2 : (2 * π * 75) ^ 2 * a ^ 3 ≤ 22500 * 3.1416 ^ 2 * 338000 ^ 3 := by
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs2 (by norm_num)) h1 (pow_pos ha 3).le
        (by positivity)
    rw [h3] at h2
    norm_num at h2
  have hhi : a ≤ 340000 := by
    by_contra hlt
    have h1 : (340000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) (not_le.1 hlt).le 3
    have h2 : 22500 * 3.1415 ^ 2 * 340000 ^ 3 ≤ (2 * π * 75) ^ 2 * a ^ 3 := by
      rw [e]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hs1 (by norm_num)) h1 (by norm_num)
        (by positivity)
    rw [h3] at h2
    norm_num at h2
  have hA : waveAmplitude 6.6743e-11 299792458
        ((36 * 1.98841e30) * (29 * 1.98841e30) / ((36 + 29) * 1.98841e30)) (2 * π * 75) a
      / (410 * 3.0857e22)
      = (4 * 6.6743e-11 * ((36 * 1.98841e30) * (29 * 1.98841e30) / ((36 + 29) * 1.98841e30))
          * 22500 / 299792458 ^ 4 / (410 * 3.0857e22)) * (π ^ 2 * a ^ 2) := by
    unfold waveAmplitude
    rw [e]
    ring
  have hb1 : (3.1415 : ℝ) ^ 2 * 338000 ^ 2 ≤ π ^ 2 * a ^ 2 :=
    mul_le_mul hs1 (pow_le_pow_left₀ (by norm_num) hlo 2) (by norm_num) (by positivity)
  have hb2 : π ^ 2 * a ^ 2 ≤ (3.1416 : ℝ) ^ 2 * 340000 ^ 2 :=
    mul_le_mul hs2 (pow_le_pow_left₀ ha.le hhi 2) (by positivity) (by norm_num)
  rw [hA]
  constructor
  · refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left hb1 (by norm_num))
    norm_num
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb2 (by norm_num)) ?_
    norm_num

end PhysicsMath.Relativity.GravitationalWaves
