module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# The absorption of sound in a viscous gas that conducts heat

Small disturbances of a perfect gas at rest, with `r = ρ'/ρ₀`, the velocity `u` and `θ = T'/T₀`:
`r_t + u_x = 0`, `u_t = -(T₀/m)(r_x + θ_x) + b u_xx`, `θ_t = -(γ-1) u_x + γχ θ_xx`. A plane wave
`e^{ikx + st}` exists exactly if
`(s + bk²)(s + γχk²) s + k²(T₀/m)(γs + γχk²) = 0`. Without conduction of heat it decays at the rate
`bk²/2` (for `b|k| < 2c`), and a tone of the angular frequency `ω` decays in space by `bω²/(2c³)` per length (Stokes):
high tones are lost first.

## Physical assumptions
- The linear equations of a perfect gas with viscosity and conduction of heat, written above
  (inputs; this file does not derive them from the equations of Navier and Stokes of the library):
  `b = (4η/3 + ζ)/ρ₀`, `χ = κ/(ρ₀c_p)`, pressure `p = ρT/m`, `c² = γT₀/m`.
- One direction of propagation; coefficients that do not depend on the frequency (no relaxation of
  molecules, an approximation).

## Main definitions
- `IsViscousWave T₀ m γ b χ r u θ`, `planeMode`, `stokesWavenumber`

## Main results
- `isViscousWave_planeMode_iff`, `exists_amplitudes_iff`
- `viscous_decay_rate`
- `stokesWavenumber_dispersion`, `tendsto_stokes_attenuation`

## Not covered
Absorption at walls, relaxation.
-/

@[expose] public section

open Filter Matrix
open Complex (I exp)
open scoped Topology

namespace PhysicsMath.FluidDynamics.Sound

/-- The **linear equations of a viscous gas that conducts heat**, along one direction. -/
structure IsViscousWave (T₀ m γ b χ : ℝ) (r u θ : ℝ → ℝ → ℂ) : Prop where
  contDiff_density : ContDiff ℝ 2 ↿r
  contDiff_velocity : ContDiff ℝ 2 ↿u
  contDiff_temperature : ContDiff ℝ 2 ↿θ
  /-- Conservation of mass. -/
  mass : ∀ t x, deriv (fun τ => r τ x) t + deriv (u t) x = 0
  /-- Newton's law with the pressure and the viscous force. -/
  momentum : ∀ t x, deriv (fun τ => u τ x) t
    = -(T₀ / m : ℝ) * (deriv (r t) x + deriv (θ t) x) + b * deriv (deriv (u t)) x
  /-- The balance of heat: compression and conduction. -/
  heat : ∀ t x, deriv (fun τ => θ τ x) t
    = -(γ - 1 : ℝ) * deriv (u t) x + (γ * χ : ℝ) * deriv (deriv (θ t)) x

/-- The plane wave `A e^{ikx + st}`. -/
noncomputable def planeMode (k s A : ℂ) : ℝ → ℝ → ℂ := fun t x => A * exp (I * k * x + s * t)

variable {T₀ m γ b χ : ℝ} {k s R U Θ : ℂ}

private theorem hasDerivAt_time (k s A : ℂ) (t x : ℝ) :
    HasDerivAt (fun τ => planeMode k s A τ x) (s * planeMode k s A t x) t := by
  refine ((((hasDerivAt_id' t).ofReal_comp.const_mul s).const_add (I * k * x)).cexp.const_mul
    A).congr_deriv ?_
  simp only [planeMode, Complex.ofReal_one]
  ring

private theorem hasDerivAt_space (k s A : ℂ) (t x : ℝ) :
    HasDerivAt (planeMode k s A t) (planeMode k s (I * k * A) t x) x := by
  refine ((((hasDerivAt_id' x).ofReal_comp.const_mul (I * k)).add_const (s * t)).cexp.const_mul
    A).congr_deriv ?_
  simp only [planeMode, Complex.ofReal_one]
  ring

private theorem deriv_space (k s A : ℂ) (t : ℝ) :
    deriv (planeMode k s A t) = planeMode k s (I * k * A) t :=
  funext fun x => (hasDerivAt_space k s A t x).deriv

private theorem contDiff_planeMode (k s A : ℂ) : ContDiff ℝ 2 ↿(planeMode k s A) := by
  have h1 : ContDiff ℝ 2 fun q : ℝ × ℝ => (q.2 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_snd
  have h2 : ContDiff ℝ 2 fun q : ℝ × ℝ => (q.1 : ℂ) :=
    Complex.ofRealCLM.contDiff.comp contDiff_fst
  exact contDiff_const.mul (ContDiff.cexp ((contDiff_const.mul h1).add (contDiff_const.mul h2)))

/-- **The amplitudes of a plane wave** obey three linear equations. -/
theorem isViscousWave_planeMode_iff :
    IsViscousWave T₀ m γ b χ (planeMode k s R) (planeMode k s U) (planeMode k s Θ) ↔
      s * R + I * k * U = 0 ∧
      s * U + (T₀ / m : ℝ) * (I * k) * (R + Θ) + b * k ^ 2 * U = 0 ∧
      s * Θ + (γ - 1 : ℝ) * (I * k) * U + (γ * χ : ℝ) * k ^ 2 * Θ = 0 := by
  have h00 : ∀ A : ℂ, planeMode k s A 0 0 = A := fun A => by simp [planeMode]
  constructor
  · intro h
    have h1 := h.mass 0 0
    have h2 := h.momentum 0 0
    have h3 := h.heat 0 0
    simp only [(hasDerivAt_time _ _ _ _ _).deriv, deriv_space, h00] at h1 h2 h3
    refine ⟨h1, ?_, ?_⟩
    · linear_combination h2 + (b : ℂ) * k ^ 2 * U * Complex.I_sq
    · linear_combination h3 + ((γ * χ : ℝ) : ℂ) * k ^ 2 * Θ * Complex.I_sq
  · rintro ⟨h1, h2, h3⟩
    refine ⟨contDiff_planeMode _ _ _, contDiff_planeMode _ _ _, contDiff_planeMode _ _ _,
      fun t x => ?_, fun t x => ?_, fun t x => ?_⟩
    all_goals
      simp only [(hasDerivAt_time _ _ _ _ _).deriv, deriv_space]
      simp only [planeMode]
    · linear_combination exp (I * k * x + s * t) * h1
    · linear_combination exp (I * k * x + s * t) * h2
        - (b : ℂ) * k ^ 2 * U * exp (I * k * x + s * t) * Complex.I_sq
    · linear_combination exp (I * k * x + s * t) * h3
        - ((γ * χ : ℝ) : ℂ) * k ^ 2 * Θ * exp (I * k * x + s * t) * Complex.I_sq

/-- **The equation of dispersion**: there are amplitudes, not all zero, exactly if
`(s + bk²)(s + γχk²)s + k²(T₀/m)(γs + γχk²) = 0`. -/
theorem exists_amplitudes_iff :
    (∃ R U Θ : ℂ, (R ≠ 0 ∨ U ≠ 0 ∨ Θ ≠ 0) ∧
        IsViscousWave T₀ m γ b χ (planeMode k s R) (planeMode k s U) (planeMode k s Θ)) ↔
      (s + b * k ^ 2) * (s + (γ * χ : ℝ) * k ^ 2) * s
        + k ^ 2 * (T₀ / m : ℝ) * (γ * s + (γ * χ : ℝ) * k ^ 2) = 0 := by
  set M : Matrix (Fin 3) (Fin 3) ℂ :=
    !![s, I * k, 0;
      (T₀ / m : ℝ) * (I * k), s + b * k ^ 2, (T₀ / m : ℝ) * (I * k);
      0, (γ - 1 : ℝ) * (I * k), s + (γ * χ : ℝ) * k ^ 2] with hM
  have hdet : M.det = (s + b * k ^ 2) * (s + (γ * χ : ℝ) * k ^ 2) * s
      + k ^ 2 * (T₀ / m : ℝ) * (γ * s + (γ * χ : ℝ) * k ^ 2) := by
    rw [det_fin_three]
    simp only [hM, of_apply, cons_val', cons_val_zero, cons_val_one, cons_val, empty_val',
      cons_val_fin_one]
    push_cast
    linear_combination (-(k ^ 2 * (T₀ / m) * (γ * s + γ * χ * k ^ 2))) * Complex.I_sq
  have hv : ∀ v : Fin 3 → ℂ, M *ᵥ v = 0 ↔
      IsViscousWave T₀ m γ b χ (planeMode k s (v 0)) (planeMode k s (v 1))
        (planeMode k s (v 2)) := by
    intro v
    rw [isViscousWave_planeMode_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
    simp only [mulVec, dotProduct, Fin.sum_univ_three, hM, of_apply, cons_val', cons_val_zero,
      cons_val_one, cons_val, empty_val', cons_val_fin_one, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Pi.zero_apply]
    refine and_congr ?_ (and_congr ?_ ?_)
    · rw [zero_mul, add_zero]
    · constructor <;> intro h <;> linear_combination h
    · constructor <;> intro h <;> linear_combination h
  rw [← hdet, ← exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨R, U, Θ, hne, h⟩
    refine ⟨![R, U, Θ], fun h0 => ?_, (hv _).2 h⟩
    have e : R = 0 ∧ U = 0 ∧ Θ = 0 :=
      ⟨congrFun h0 0, congrFun h0 1, congrFun h0 2⟩
    rcases hne with h | h | h
    exacts [h e.1, h e.2.1, h e.2.2]
  · rintro ⟨v, hne, h⟩
    refine ⟨v 0, v 1, v 2, ?_, (hv v).1 h⟩
    by_contra h0
    simp only [not_or, not_not] at h0
    refine hne (funext fun i => ?_)
    fin_cases i
    exacts [h0.1, h0.2.1, h0.2.2]

/-- **Without conduction of heat** a wave of the wave number `k` with `b|k| < 2c` decays at the rate
`bk²/2`: a root of `s² + bk²s + c²k² = 0` has the real part `-bk²/2`. -/
theorem viscous_decay_rate {b c k : ℝ} {s : ℂ} (hb : (b * k) ^ 2 < (2 * c) ^ 2)
    (h : s ^ 2 + b * k ^ 2 * s + c ^ 2 * k ^ 2 = 0) : s.re = -(b * k ^ 2 / 2) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hs : s = 0 := by simpa using h
    simp [hs]
  set w : ℂ := s + (b * k ^ 2 / 2 : ℝ) with hw
  have hpos : 0 < c ^ 2 * k ^ 2 - (b * k ^ 2 / 2) ^ 2 := by
    have e : c ^ 2 * k ^ 2 - (b * k ^ 2 / 2) ^ 2 = k ^ 2 / 4 * ((2 * c) ^ 2 - (b * k) ^ 2) := by
      ring
    rw [e]
    exact mul_pos (div_pos (pow_two_pos_of_ne_zero hk) (by norm_num)) (sub_pos.2 hb)
  have hw2 : w ^ 2 = -((c ^ 2 * k ^ 2 - (b * k ^ 2 / 2) ^ 2 : ℝ) : ℂ) := by
    rw [hw]
    push_cast
    linear_combination h
  have him := congrArg Complex.im hw2
  have hre := congrArg Complex.re hw2
  simp only [pow_two w, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.ofReal_re, Complex.ofReal_im, neg_zero] at hre him
  have h0 : w.re = 0 := by
    have h2 : w.re * w.im = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact h3
    · rw [h3, mul_zero, sub_zero] at hre
      nlinarith [mul_self_nonneg w.re]
  simp only [hw, Complex.add_re, Complex.ofReal_re] at h0
  linarith

/-! ### A tone of a given frequency (Stokes) -/

/-- The complex wave number `k = ω (c² - iωb)^{-1/2}` of a tone in a viscous gas. -/
noncomputable def stokesWavenumber (c b ω : ℝ) : ℂ :=
  ω * ((c : ℂ) ^ 2 - I * ω * b) ^ (-(1 / 2) : ℂ)

/-- The wave number solves the equation of dispersion `s² + bk²s + c²k² = 0` with `s = -iω`. -/
theorem stokesWavenumber_dispersion {c b ω : ℝ} (hc : c ≠ 0) :
    (-(I * ω)) ^ 2 + b * stokesWavenumber c b ω ^ 2 * (-(I * ω))
      + c ^ 2 * stokesWavenumber c b ω ^ 2 = 0 := by
  set z : ℂ := (c : ℂ) ^ 2 - I * ω * b with hz
  have hz0 : z ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hz, pow_two] at this
    exact hc this
  have hsq : (z ^ (-(1 / 2) : ℂ)) ^ 2 = z⁻¹ := by
    rw [sq, ← Complex.cpow_add _ _ hz0, show (-(1 / 2) + -(1 / 2) : ℂ) = -1 by ring,
      Complex.cpow_neg_one]
  have hk : stokesWavenumber c b ω ^ 2 * z = (ω : ℂ) ^ 2 := by
    rw [stokesWavenumber, ← hz, mul_pow, hsq, mul_assoc, inv_mul_cancel₀ hz0, mul_one]
  rw [hz] at hk
  linear_combination hk + (ω : ℂ) ^ 2 * Complex.I_sq

/-- **The law of Stokes**: the attenuation per length `Im k` obeys `Im k · 2c³/(bω²) → 1` for low
frequencies. -/
theorem tendsto_stokes_attenuation {c b : ℝ} (hc : 0 < c) (hb : b ≠ 0) :
    Tendsto (fun ω => (stokesWavenumber c b ω).im * (2 * c ^ 3) / (b * ω ^ 2)) (𝓝[≠] 0)
      (𝓝 1) := by
  set f : ℝ → ℂ := fun ω => ((c : ℂ) ^ 2 - I * ω * b) ^ (-(1 / 2) : ℂ) with hf
  have hc2 : ((c : ℂ) ^ 2) = ((c ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hf0 : f 0 = (c : ℂ)⁻¹ := by
    have e : f 0 = ((c ^ 2 : ℝ) : ℂ) ^ ((-(1 / 2) : ℝ) : ℂ) := by
      simp only [hf, Complex.ofReal_zero, mul_zero, zero_mul, sub_zero, hc2]
      push_cast
      ring_nf
    rw [e, ← Complex.ofReal_cpow (sq_nonneg c), Real.rpow_neg (sq_nonneg c), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hc.le, Complex.ofReal_inv]
  have hslit : (c : ℂ) ^ 2 - I * (0 : ℝ) * b ∈ Complex.slitPlane := by
    refine Or.inl ?_
    simp [pow_two, hc]
  have hd : HasDerivAt f (I * b / (2 * c ^ 3)) 0 := by
    have hz : HasDerivAt (fun ω : ℝ => (c : ℂ) ^ 2 - I * ω * b) (-(I * b)) 0 := by
      have h := ((((hasDerivAt_id' (0 : ℝ)).ofReal_comp).const_mul I).mul_const (b : ℂ)).const_sub
        ((c : ℂ) ^ 2)
      simpa using h
    have hp := (Complex.hasStrictDerivAt_cpow_const (c := (-(1 / 2) : ℂ)) hslit).hasDerivAt.comp
      (h := fun ω : ℝ => (c : ℂ) ^ 2 - I * ω * b) (0 : ℝ) hz
    refine hp.congr_deriv ?_
    have h0 : (c : ℂ) ^ 2 - I * (0 : ℝ) * b ≠ 0 := Complex.slitPlane_ne_zero hslit
    rw [Complex.cpow_sub _ _ h0, Complex.cpow_one]
    have e : ((c : ℂ) ^ 2 - I * (0 : ℝ) * b) ^ (-(1 / 2) : ℂ) = (c : ℂ)⁻¹ := hf0
    rw [e]
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    simp only [Complex.ofReal_zero, mul_zero, zero_mul, sub_zero]
    field_simp
  have h := hd.tendsto_slope_zero
  have him := (Complex.continuous_im.tendsto _).comp h
  have e : (I * b / (2 * c ^ 3) : ℂ).im = b / (2 * c ^ 3) := by
    rw [show (I * b / (2 * c ^ 3) : ℂ) = ((b / (2 * c ^ 3) : ℝ) : ℂ) * I by push_cast; ring]
    simp [-Complex.ofReal_div]
  rw [e] at him
  have h2 := him.mul_const (2 * c ^ 3 / b)
  have hc0 := hc.ne'
  rw [show b / (2 * c ^ 3) * (2 * c ^ 3 / b) = 1 by field_simp] at h2
  refine h2.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ω (hω : ω ≠ 0)
  have h1 : (f (0 + ω) - f 0).im = (f ω).im := by
    rw [zero_add, hf0, Complex.sub_im, ← Complex.ofReal_inv, Complex.ofReal_im, sub_zero]
  have h3 : (stokesWavenumber c b ω).im = ω * (f ω).im := by
    rw [stokesWavenumber, Complex.im_ofReal_mul]
  simp only [Function.comp_apply, Complex.smul_im, smul_eq_mul, h1, h3]
  field_simp

end PhysicsMath.FluidDynamics.Sound
