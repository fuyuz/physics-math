module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
public import PhysicsMath.ClassicalMechanics.RotatingFrames.Frame
public import PhysicsMath.Mathematics.LinearOscillator

/-!
# Foucault's pendulum

The small swings of a pendulum at the latitude `λ` on the rotating earth. In the horizontal plane,
with `q = east + i north`,

`q'' + 2iΩ_z q' + ω₀² q = 0`, `Ω_z = Ω sin λ`.

## Physical assumptions
Newton's equation in the frame of the earth (`Frame.lean`). Approximations, all inputs: the swing
is small (so that the pendulum is a harmonic oscillator of frequency `ω₀` and moves
horizontally), the centrifugal acceleration is neglected (it is mostly absorbed into the
direction of the vertical), the vertical velocity is neglected in the Coriolis acceleration
(`horizontal_coriolis`), and the earth turns uniformly.

## Main results
- `horizontal_coriolis`: the horizontal Coriolis acceleration is `-2iΩ_z q'`
- `IsFoucaultMotion.position_eq`: all solutions: `e^{-iΩ_z t}` times an elliptic motion with the
  frequency `√(ω₀² + Ω_z²)`
- `IsFoucaultMotion.position_eq_swing`: a pendulum pushed from its rest position swings in a
  vertical plane that turns with the angular velocity `-Ω sin λ`
- `precessionPeriod_eq`: the plane turns once in `T/|sin λ|`, `T` the period of the earth
- `precessionPeriod_paris`: at the latitude of Paris, between `31.7` and `31.9` hours

## References
- L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*,
  C. R. Acad. Sci. Paris **32**, 135 (1851)
-/

@[expose] public section

open Real Complex PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.RigidBodies
  PhysicsMath.ClassicalMechanics.Kepler

namespace PhysicsMath.ClassicalMechanics.RotatingFrames

/-- **The horizontal Coriolis acceleration**: for the angular velocity `(0, Ω cos λ, Ω sin λ)` (in
the directions east, north, up) and a horizontal velocity `w`, the east and north components of
`-2Ω × w` are the real and imaginary part of `-2iΩ sin λ (w₀ + i w₁)`. -/
theorem horizontal_coriolis (Ω lat : ℝ) {w : Space} (hw : w 2 = 0) :
    (((-(2 : ℝ)) • cross !₂[0, Ω * Real.cos lat, Ω * Real.sin lat] w) 0 : ℂ)
      + ((((-(2 : ℝ)) • cross !₂[0, Ω * Real.cos lat, Ω * Real.sin lat] w) 1 : ℝ) : ℂ) * I
      = -2 * I * (Ω * Real.sin lat : ℝ) * ((w 0 : ℂ) + (w 1 : ℂ) * I) := by
  simp only [PiLp.smul_apply, cross_apply_zero, cross_apply_one, hw, smul_eq_mul]
  apply Complex.ext <;>
    simp [-ofReal_sin, -ofReal_cos, Complex.mul_re, Complex.mul_im] <;> ring

/-- A motion of Foucault's pendulum in the complex horizontal plane: position `q`, velocity `p`,
with the Coriolis frequency `Ω_z` and the frequency `ω₀` of the pendulum. -/
structure IsFoucaultMotion (Ωz ω₀ : ℝ) (q p : ℝ → ℂ) : Prop where
  /-- `p` is the velocity. -/
  hasDerivAt_position : ∀ t, HasDerivAt q (p t) t
  /-- `q'' + 2iΩ_z q' + ω₀² q = 0`. -/
  hasDerivAt_velocity : ∀ t, HasDerivAt p (-(2 * I * Ωz * p t) - ω₀ ^ 2 * q t) t

variable {Ωz ω₀ : ℝ} {q p : ℝ → ℂ}

private theorem complex_oscillator {μ : ℝ} {y v : ℝ → ℂ} (hy : ∀ t, HasDerivAt y (v t) t)
    (hv : ∀ t, HasDerivAt v (-(μ : ℂ) * y t) t) (t : ℝ) :
    y t = y 0 * (cosMode μ t : ℂ) + v 0 * (sinMode μ t : ℂ) := by
  have part : ∀ L : ℂ →L[ℝ] ℝ, (∀ (c : ℝ) z, L ((c : ℂ) * z) = c * L z) →
      L (y t) = L (y 0) * cosMode μ t + L (v 0) * sinMode μ t := fun L hL => by
    refine eq_cosMode_add_sinMode (y := fun s => L (y s)) (v := fun s => L (v s))
      (fun s => L.hasFDerivAt.comp_hasDerivAt s (hy s)) (fun s => ?_) t
    refine (L.hasFDerivAt.comp_hasDerivAt s (hv s)).congr_deriv ?_
    rw [← ofReal_neg, hL]
  apply Complex.ext
  · have := part reCLM fun c z => by simp
    simp only [reCLM_apply] at this
    simp [this]
  · have := part imCLM fun c z => by simp
    simp only [imCLM_apply] at this
    simp [this]

private theorem hasDerivAt_phase (Ωz t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (I * Ωz * s)) (I * Ωz * Complex.exp (I * Ωz * t)) t := by
  have h : HasDerivAt (fun s : ℝ => I * Ωz * (s : ℂ)) (I * Ωz) t := by
    simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * (Ωz : ℂ))
  exact h.cexp.congr_deriv (mul_comm _ _)

/-- **All motions**: `q = e^{-iΩ_z t} (q₀ C + (q₀' + iΩ_z q₀) S)`, where `C` and `S` solve
`y'' + (ω₀² + Ω_z²) y = 0`. -/
theorem IsFoucaultMotion.position_eq (h : IsFoucaultMotion Ωz ω₀ q p) (t : ℝ) :
    q t = Complex.exp (-(I * Ωz * t)) * (q 0 * (cosMode (ω₀ ^ 2 + Ωz ^ 2) t : ℂ)
      + (p 0 + I * Ωz * q 0) * (sinMode (ω₀ ^ 2 + Ωz ^ 2) t : ℂ)) := by
  set E : ℝ → ℂ := fun s => Complex.exp (I * Ωz * s) with hE
  have h1 : ∀ s, HasDerivAt (fun s => E s * q s) (E s * (p s + I * Ωz * q s)) s := fun s =>
    ((hasDerivAt_phase Ωz s).mul (h.hasDerivAt_position s)).congr_deriv (by simp only [hE]; ring)
  have h2 : ∀ s, HasDerivAt (fun s => E s * (p s + I * Ωz * q s))
      (-((ω₀ ^ 2 + Ωz ^ 2 : ℝ) : ℂ) * (E s * q s)) s := fun s => by
    refine ((hasDerivAt_phase Ωz s).mul ((h.hasDerivAt_velocity s).add
      ((h.hasDerivAt_position s).const_mul (I * Ωz)))).congr_deriv ?_
    simp only [hE, Pi.add_apply]
    push_cast
    linear_combination ((Ωz : ℂ) ^ 2 * q s * Complex.exp (I * Ωz * s)) * I_sq
  have key := complex_oscillator h1 h2 t
  have e0 : E 0 = 1 := by simp [hE]
  rw [e0, one_mul, one_mul] at key
  rw [← key, ← mul_assoc]
  simp only [hE]
  rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]

/-- Motions exist for all initial values. -/
theorem isFoucaultMotion_of_initial (Ωz ω₀ : ℝ) (q₀ p₀ : ℂ) :
    ∃ q p : ℝ → ℂ, IsFoucaultMotion Ωz ω₀ q p ∧ q 0 = q₀ ∧ p 0 = p₀ := by
  set μ := ω₀ ^ 2 + Ωz ^ 2 with hμ
  set a := p₀ + I * Ωz * q₀ with ha
  set y : ℝ → ℂ := fun t => q₀ * (cosMode μ t : ℂ) + a * (sinMode μ t : ℂ) with hy
  set v : ℝ → ℂ := fun t => q₀ * ((-μ * sinMode μ t : ℝ) : ℂ) + a * (cosMode μ t : ℂ) with hv
  have hyd : ∀ t, HasDerivAt y (v t) t := fun t =>
    ((hasDerivAt_cosMode μ t).ofReal_comp.const_mul q₀).add
      ((hasDerivAt_sinMode μ t).ofReal_comp.const_mul a)
  have hvd : ∀ t, HasDerivAt v (-(μ : ℂ) * y t) t := fun t => by
    refine ((((hasDerivAt_sinMode μ t).const_mul (-μ)).ofReal_comp.const_mul q₀).add
      ((hasDerivAt_cosMode μ t).ofReal_comp.const_mul a)).congr_deriv ?_
    simp only [hy]
    push_cast
    ring
  set F : ℝ → ℂ := fun t => Complex.exp (I * ((-Ωz : ℝ) : ℂ) * t) with hF
  refine ⟨fun t => F t * y t, fun t => F t * (v t - I * Ωz * y t), ⟨fun t => ?_, fun t => ?_⟩,
    by simp [hF, hy], ?_⟩
  · refine ((hasDerivAt_phase (-Ωz) t).mul (hyd t)).congr_deriv ?_
    simp only [hF]
    push_cast
    ring
  · refine ((hasDerivAt_phase (-Ωz) t).mul
      ((hvd t).sub ((hyd t).const_mul (I * Ωz)))).congr_deriv ?_
    simp only [hF, hμ, hy, Pi.sub_apply]
    push_cast
    linear_combination (-((Ωz : ℂ) ^ 2 * (q₀ * (cosMode μ t : ℂ) + a * (sinMode μ t : ℂ))
      * Complex.exp (I * -(Ωz : ℂ) * t))) * I_sq
  · simp [hF, hy, hv, ha]

/-- **The plane of the swing turns.** A pendulum that is pushed from its rest position is at every
time on the line through the origin that has turned by the angle `-Ω_z t` from the direction of the
push. -/
theorem IsFoucaultMotion.position_eq_swing (h : IsFoucaultMotion Ωz ω₀ q p) (hq : q 0 = 0)
    (t : ℝ) : q t = Complex.exp (-(I * Ωz * t)) * ((sinMode (ω₀ ^ 2 + Ωz ^ 2) t : ℂ) * p 0) := by
  rw [h.position_eq, hq, zero_mul, zero_add, mul_zero, add_zero, mul_comm (p 0)]

/-- The time in which the swing plane turns once, at the latitude `lat` for the angular velocity
`2π/T` of the earth. At the equator, where the plane does not turn, this is the junk value
`0`. -/
noncomputable def precessionPeriod (T lat : ℝ) : ℝ := 2 * π / |2 * π / T * Real.sin lat|

/-- After the precession period the phase factor of the swing plane has returned. -/
theorem exp_precessionPeriod {T lat : ℝ} (hT : 0 < T) (hs : Real.sin lat ≠ 0) :
    Complex.exp (-(I * (2 * π / T * Real.sin lat : ℝ) * precessionPeriod T lat)) = 1 := by
  have hΩ : 2 * π / T * Real.sin lat ≠ 0 := mul_ne_zero (by positivity) hs
  rw [precessionPeriod]
  set Ω := 2 * π / T * Real.sin lat
  rw [Complex.exp_eq_one_iff]
  rcases lt_or_gt_of_ne hΩ with h | h
  · refine ⟨1, ?_⟩
    rw [abs_of_neg h]
    have : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hΩ
    push_cast
    field_simp
  · refine ⟨-1, ?_⟩
    rw [abs_of_pos h]
    have : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hΩ
    push_cast
    field_simp

/-- **The swing plane turns once in `T/|sin λ|`**, where `T` is the period of the earth. -/
theorem precessionPeriod_eq {T : ℝ} (hT : 0 < T) (lat : ℝ) :
    precessionPeriod T lat = T / |Real.sin lat| := by
  rw [precessionPeriod, abs_mul, abs_of_pos (by positivity : 0 < 2 * π / T),
    div_mul_eq_div_div, div_div_cancel₀ (by positivity : 2 * π ≠ 0)]

private theorem sin_paris :
    0.7529 < Real.sin (48.85 * π / 180) ∧ Real.sin (48.85 * π / 180) < 0.7531 := by
  set δ := 3.85 * π / 180 with hδ
  have e : 48.85 * π / 180 = π / 4 + δ := by rw [hδ]; ring
  have hδ0 : 0.067195 < δ := by rw [hδ]; linarith [pi_gt_d6]
  have hδ1 : δ < 0.067196 := by rw [hδ]; linarith [pi_lt_d6]
  have hs2 : (1.41421 : ℝ) < √2 := by rw [lt_sqrt (by norm_num)]; norm_num
  have hs3 : √2 < 1.41422 := by rw [sqrt_lt' (by norm_num)]; norm_num
  have hδp : 0 < δ := by linarith
  have c1 := one_sub_sq_div_two_le_cos (x := δ)
  have c2 := cos_le_one_sub_sq_div_two_add_pow_four δ
  have s1 := sin_gt_sub_cube hδp
  have s2 := sin_le hδp.le
  have h2 : δ ^ 2 < 0.004516 := by nlinarith
  have h5 : 0.004515 < δ ^ 2 := by nlinarith
  have h3 : δ ^ 3 < 0.000304 := by nlinarith
  have h4 : δ ^ 4 < 0.0000205 := by nlinarith
  have lo : 1.0648 < Real.cos δ + Real.sin δ := by linarith
  have hi : Real.cos δ + Real.sin δ < 1.06496 := by linarith
  have key : Real.sin (48.85 * π / 180) = √2 / 2 * (Real.cos δ + Real.sin δ) := by
    rw [e, Real.sin_add, sin_pi_div_four, cos_pi_div_four]
    ring
  rw [key]
  constructor <;> nlinarith

/-- **Paris**: with the sidereal day of `23.9345` hours and the latitude `48.85°`, the swing plane
turns once in between `31.7` and `31.9` hours. -/
theorem precessionPeriod_paris :
    31.7 < precessionPeriod 23.9345 (48.85 * π / 180)
      ∧ precessionPeriod 23.9345 (48.85 * π / 180) < 31.9 := by
  obtain ⟨h1, h2⟩ := sin_paris
  have h0 : 0 < Real.sin (48.85 * π / 180) := by linarith
  rw [precessionPeriod_eq (by norm_num), abs_of_pos h0, lt_div_iff₀ h0, div_lt_iff₀ h0]
  constructor <;> linarith

end PhysicsMath.ClassicalMechanics.RotatingFrames
