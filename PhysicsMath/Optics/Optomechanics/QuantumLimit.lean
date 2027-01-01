module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import PhysicsMath.Optics.Optomechanics.RadiationPressure

/-!
# Measuring a position with light

Light in resonance with the cavity (`Δ = 0`, amplitude `α` real) measures the position `x` of the
mirror: the phase quadrature of the light that comes out shifts by `2 G α √κ χ x`,
`χ = 1/(κ/2 - iω)`, and the fluctuations of the amplitude quadrature of the light that goes in push
the mirror. With a mirror that responds with `χ_m` to forces, the position that is read off
contains, besides the signal, the noise `c_Y Y_in + c_X X_in`. For vacuum going in:

* The imprecision `S_imp ∝ 1/α²` and the force noise `S_F ∝ α²` have `S_imp S_F = ħ²/4`, and the
  added noise `S_imp + |χ_m|² S_F` is **at least `ħ |χ_m|`**, reached at one power. At the resonance
  of the mirror this is `ħ |Im χ_m|`, the noise of the mirror in its ground state.
* Reading another quadrature, the two noises cancel in part, and the bound becomes
  **`ħ |Im χ_m|`** at every frequency (variational readout).
* Squeezed light changes the power at which `ħ |χ_m|` is reached, not the bound (Caves).
* The light that comes out has in some quadrature less noise than the vacuum (ponderomotive
  squeezing).

## Physical assumptions
Inputs: the linearized equations of the cavity in resonance with the noise of the light that goes
in, and the relation `a_out = a_in + √κ a` for the light that comes out; the linear response
`x = χ_m F` of the mirror; the symmetrized spectra `S_XX = S_YY = 1`, `S_XY = 0` of the
quadratures `X = a + a†`, `Y = -i (a - a†)` of the vacuum, and `e^{2r}`, `e^{-2r}` of squeezed
vacuum. The spectrum `ħ |Im χ_m|` of an oscillator in its ground state is not derived here.

## Main definitions
- `mechanicalSusceptibility`, `Readout` (the parameters), `Readout.addedNoise`,
  `Readout.outputNoise`

## Main results
- `Readout.output_eq`, `Readout.position_estimate`: the noises follow from the equations
- `Readout.imprecision_mul_forceNoise`
- `Readout.hbar_norm_le_addedNoise`, `Readout.exists_power_addedNoise_eq`: **the standard quantum
  limit**
- `Readout.hbar_abs_im_le_addedNoise`, `Readout.exists_variational_eq`: the bound with correlations
- `Readout.addedNoise_squeezed`
- `Readout.exists_outputNoise_lt_one`

## Not covered
Detuned light, losses of the light before detection, thermal noise of the mirror.

## References
- C. M. Caves, *Quantum-mechanical noise in an interferometer*, Phys. Rev. D 23, 1693 (1981)
- H. J. Kimble, Y. Levin, A. B. Matsko, K. S. Thorne, S. P. Vyatchanin, *Conversion of conventional
  gravitational-wave interferometers into quantum nondemolition interferometers by modifying their
  input and/or output optics*, Phys. Rev. D 65, 022002 (2001)
- C. Fabre, M. Pinard, S. Bourzeix, A. Heidmann, E. Giacobino, S. Reynaud, *Quantum-noise reduction
  using a cavity with a movable mirror*, Phys. Rev. A 49, 1337 (1994)
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
-/

@[expose] public section

open Complex

namespace PhysicsMath.Optics.Optomechanics

/-- The response `1/(m (Ω² - ω² - i Γ ω))` of a damped oscillator to a force. -/
noncomputable def mechanicalSusceptibility (m Ω Γ ω : ℝ) : ℂ :=
  1 / (m * (Ω ^ 2 - ω ^ 2 - I * Γ * ω))

/-- At its resonance the response of a damped oscillator is purely imaginary. -/
theorem norm_mechanicalSusceptibility_resonance (m Ω Γ : ℝ) :
    ‖mechanicalSusceptibility m Ω Γ Ω‖ = |(mechanicalSusceptibility m Ω Γ Ω).im| := by
  have e : mechanicalSusceptibility m Ω Γ Ω = I * (((m * Γ * Ω)⁻¹ : ℝ) : ℂ) := by
    have h : (m : ℂ) * (Ω ^ 2 - Ω ^ 2 - I * Γ * Ω) = ((m * Γ * Ω : ℝ) : ℂ) * -I := by
      push_cast
      ring
    rw [mechanicalSusceptibility, h, one_div, mul_inv, inv_neg, inv_I, neg_neg, ofReal_inv,
      mul_comm]
  rw [e, norm_mul, norm_I, one_mul, I_mul_im, ofReal_re, norm_real, Real.norm_eq_abs]

/-- A resonant measurement of the position of a mirror with light. -/
structure Readout where
  /-- The rate `κ` at which the light leaves the cavity. -/
  loss : ℝ
  /-- The change `G` of the frequency of the cavity per displacement. -/
  pull : ℝ
  /-- Planck's constant `ħ`. -/
  hbar : ℝ
  /-- The amplitude `α` of the light in the cavity. -/
  amp : ℝ
  loss_pos : 0 < loss
  pull_pos : 0 < pull
  hbar_pos : 0 < hbar
  amp_pos : 0 < amp

namespace Readout

variable (R : Readout) (ω : ℝ) (χm : ℂ)

/-- The response `χ = 1/(κ/2 - iω)` of the cavity in resonance. -/
noncomputable def cavity : ℂ := 1 / (R.loss / 2 - I * ω)

/-- The factor `1 - κ χ` by which the light is reflected. -/
noncomputable def reflection : ℂ := 1 - R.loss * R.cavity ω

/-- The shift `2 G α √κ χ` of the outgoing phase quadrature per displacement. -/
noncomputable def gain : ℂ := 2 * R.pull * R.amp * √R.loss * R.cavity ω

/-- The coefficient `c_Y` of the incoming phase noise in the position that is read off. -/
noncomputable def imprecisionCoeff : ℂ := R.reflection ω / R.gain ω

/-- The coefficient `c_X` of the incoming amplitude noise, which moves the mirror. -/
noncomputable def backActionCoeff : ℂ :=
  -(χm * (R.hbar * R.pull * R.amp * √R.loss * R.cavity ω))

/-- The strength `β = 2 ħ G² α² κ |χ|²` of the measurement, proportional to the power. -/
noncomputable def strength : ℝ := 2 * R.hbar * R.pull ^ 2 * R.amp ^ 2 * R.loss * ‖R.cavity ω‖ ^ 2

private theorem denom_ne_zero : (R.loss / 2 - I * ω : ℂ) ≠ 0 := fun h => by
  have := congrArg re h
  simp only [sub_re, div_ofNat_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, sub_zero, zero_re] at this
  linarith [R.loss_pos]

theorem cavity_ne_zero : R.cavity ω ≠ 0 := one_div_ne_zero (R.denom_ne_zero ω)

theorem strength_pos : 0 < R.strength ω := by
  have := R.hbar_pos
  have := R.pull_pos
  have := R.amp_pos
  have := R.loss_pos
  have := norm_pos_iff.2 (R.cavity_ne_zero ω)
  unfold strength
  positivity

private theorem gain_ne_zero : R.gain ω ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) ?_) ?_)
    (R.cavity_ne_zero ω)
  · exact ofReal_ne_zero.2 R.pull_pos.ne'
  · exact ofReal_ne_zero.2 R.amp_pos.ne'
  · exact ofReal_ne_zero.2 (Real.sqrt_pos.2 R.loss_pos).ne'

/-- **The light that comes out.** The components `d`, `d'` of the light in the cavity and of its
adjoint at the frequency `ω` obey the linearized equations with the incoming light `u`, `u'`. Then
the amplitude quadrature is only reflected, the phase quadrature carries the position, and the
force on the mirror is set by the incoming amplitude quadrature. -/
theorem output_eq {x u u' d d' : ℂ}
    (h : -I * ω * d = -(R.loss / 2) * d + I * R.pull * R.amp * x - √R.loss * u)
    (h' : -I * ω * d' = -(R.loss / 2) * d' - I * R.pull * R.amp * x - √R.loss * u') :
    (u + √R.loss * d) + (u' + √R.loss * d') = R.reflection ω * (u + u')
      ∧ -I * ((u + √R.loss * d) - (u' + √R.loss * d'))
        = R.reflection ω * (-I * (u - u')) + R.gain ω * x
      ∧ (R.hbar : ℂ) * R.pull * R.amp * (d + d')
        = -(R.hbar * R.pull * R.amp * √R.loss * R.cavity ω) * (u + u') := by
  have hD := R.denom_ne_zero ω
  have hd : d = R.cavity ω * (I * R.pull * R.amp * x - √R.loss * u) := by
    rw [cavity, one_div_mul_eq_div, eq_div_iff hD]
    linear_combination h
  have hd' : d' = R.cavity ω * (-(I * R.pull * R.amp * x) - √R.loss * u') := by
    rw [cavity, one_div_mul_eq_div, eq_div_iff hD]
    linear_combination h'
  have hκ : (√R.loss : ℂ) ^ 2 = R.loss := by
    rw [← ofReal_pow, Real.sq_sqrt R.loss_pos.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [hd, hd', reflection]
    linear_combination (-(R.cavity ω) * (u + u')) * hκ
  · rw [hd, hd', reflection, gain]
    linear_combination (I * R.cavity ω * (u - u')) * hκ
      - (2 * R.cavity ω * √R.loss * R.pull * R.amp * x) * I_sq
  · rw [hd, hd']
    ring

/-- **The position that is read off.** If the mirror responds with `χ_m` to an external force `F`
and to the light, then the outgoing `Y + cot θ X`, divided by the gain, is the signal `χ_m F` plus
the noise `c_Y Y_in + (c_X + cot θ c_Y) X_in`. -/
theorem position_estimate {x F u u' d d' : ℂ} (ct : ℝ)
    (h : -I * ω * d = -(R.loss / 2) * d + I * R.pull * R.amp * x - √R.loss * u)
    (h' : -I * ω * d' = -(R.loss / 2) * d' - I * R.pull * R.amp * x - √R.loss * u')
    (hx : x = χm * (F + R.hbar * R.pull * R.amp * (d + d'))) :
    (-I * ((u + √R.loss * d) - (u' + √R.loss * d'))
        + ct * ((u + √R.loss * d) + (u' + √R.loss * d'))) / R.gain ω
      = χm * F + (R.imprecisionCoeff ω * (-I * (u - u'))
        + (R.backActionCoeff ω χm + ct * R.imprecisionCoeff ω) * (u + u')) := by
  obtain ⟨h1, h2, h3⟩ := R.output_eq ω h h'
  have hg := R.gain_ne_zero ω
  rw [h1, h2]
  rw [h3] at hx
  rw [div_eq_iff hg, imprecisionCoeff, backActionCoeff]
  field_simp
  linear_combination (R.gain ω) * hx

private theorem reflection_eq :
    R.reflection ω = -(R.loss / 2 + I * ω) * R.cavity ω := by
  have h : (R.loss / 2 - I * ω : ℂ) * R.cavity ω = 1 := mul_one_div_cancel (R.denom_ne_zero ω)
  rw [reflection]
  linear_combination -h

/-- The back action is the imprecision times `β χ_m`. -/
theorem backActionCoeff_eq :
    R.backActionCoeff ω χm = R.strength ω * χm * R.imprecisionCoeff ω := by
  have hD := R.denom_ne_zero ω
  have hn : ((‖R.cavity ω‖ : ℝ) : ℂ) ^ 2
      = 1 / ((R.loss / 2 - I * ω) * (R.loss / 2 + I * ω)) := by
    rw [← mul_conj', cavity, map_div₀, map_one, map_sub, map_mul, conj_I, conj_ofReal,
      map_div₀, conj_ofReal, map_ofNat, one_div_mul_one_div, neg_mul, sub_neg_eq_add]
  have hD' : (R.loss / 2 + I * ω : ℂ) ≠ 0 := fun h => by
    have := congrArg re h
    simp only [add_re, div_ofNat_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
      sub_self, add_zero, zero_re] at this
    linarith [R.loss_pos]
  have hg := R.gain_ne_zero ω
  have hG : (R.pull : ℂ) ≠ 0 := ofReal_ne_zero.2 R.pull_pos.ne'
  have hA : (R.amp : ℂ) ≠ 0 := ofReal_ne_zero.2 R.amp_pos.ne'
  have hS : (√R.loss : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 R.loss_pos).ne'
  have hκ : (√R.loss : ℂ) ^ 2 = R.loss := by
    rw [← ofReal_pow, Real.sq_sqrt R.loss_pos.le]
  have hc : R.cavity ω = 1 / (R.loss / 2 - I * ω) := rfl
  rw [backActionCoeff, imprecisionCoeff, strength, reflection_eq, gain]
  push_cast
  rw [hn, hc]
  generalize (R.loss / 2 - I * ω : ℂ) = D at hD ⊢
  generalize (R.loss / 2 + I * ω : ℂ) = D' at hD' ⊢
  rw [← hκ]
  field_simp

/-- `|c_Y|² = ħ/(2β)`. -/
theorem norm_sq_imprecisionCoeff :
    ‖R.imprecisionCoeff ω‖ ^ 2 = R.hbar / (2 * R.strength ω) := by
  have hr : ‖R.reflection ω‖ = 1 := by
    have e : R.reflection ω
        = -((starRingEnd ℂ) (R.loss / 2 - I * ω) / (R.loss / 2 - I * ω)) := by
      rw [reflection_eq, cavity, map_sub, map_mul, conj_I, conj_ofReal, map_div₀, conj_ofReal,
        map_ofNat]
      ring
    rw [e, norm_neg, norm_div, RCLike.norm_conj, div_self (norm_ne_zero_iff.2
      (R.denom_ne_zero ω))]
  have hg : ‖R.gain ω‖ = 2 * R.pull * R.amp * √R.loss * ‖R.cavity ω‖ := by
    rw [gain]
    simp only [norm_mul, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat,
      abs_of_pos R.pull_pos, abs_of_pos R.amp_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc := norm_ne_zero_iff.2 (R.cavity_ne_zero ω)
  have := R.hbar_pos.ne'
  have := R.pull_pos.ne'
  have := R.amp_pos.ne'
  have := R.loss_pos.ne'
  rw [imprecisionCoeff, norm_div, hr, hg, strength, div_pow, one_pow, mul_pow,
    mul_pow, Real.sq_sqrt R.loss_pos.le]
  field_simp

/-- **Imprecision and force noise**: `S_imp S_F = ħ²/4` for vacuum going in. -/
theorem imprecision_mul_forceNoise :
    ‖R.imprecisionCoeff ω‖ ^ 2
        * ‖(R.hbar : ℂ) * R.pull * R.amp * √R.loss * R.cavity ω‖ ^ 2 = R.hbar ^ 2 / 4 := by
  have h : ‖(R.hbar : ℂ) * R.pull * R.amp * √R.loss * R.cavity ω‖ ^ 2
      = R.hbar * R.strength ω / 2 := by
    simp only [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos R.hbar_pos,
      abs_of_pos R.pull_pos, abs_of_pos R.amp_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [strength, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt R.loss_pos.le]
    ring
  have := (R.strength_pos ω).ne'
  rw [h, norm_sq_imprecisionCoeff]
  field_simp
  ring

/-- The spectrum of the noise of the position that is read off from `Y + cot θ X`, for incoming
quadratures with the spectra `sX`, `sY` and no correlation between them. -/
noncomputable def addedNoise (ct sX sY : ℝ) : ℝ :=
  ‖R.imprecisionCoeff ω‖ ^ 2 * sY
    + ‖R.backActionCoeff ω χm + ct * R.imprecisionCoeff ω‖ ^ 2 * sX

theorem addedNoise_eq (ct sX sY : ℝ) :
    R.addedNoise ω χm ct sX sY
      = R.hbar / (2 * R.strength ω) * (sY + ‖R.strength ω * χm + ct‖ ^ 2 * sX) := by
  rw [addedNoise, backActionCoeff_eq, ← add_mul, norm_mul, mul_pow, norm_sq_imprecisionCoeff]
  ring

private theorem addedNoise_standard (sX sY : ℝ) :
    R.addedNoise ω χm 0 sX sY
      = R.hbar / (2 * R.strength ω) * (sY + (R.strength ω * ‖χm‖) ^ 2 * sX) := by
  rw [addedNoise_eq, ofReal_zero, add_zero, norm_mul, norm_real,
    Real.norm_of_nonneg (R.strength_pos ω).le]

/-- **Squeezed light** with the spectra `e^{2r}`, `e^{-2r}`: the bound `ħ |χ_m|` stays, and it is
reached at the strength `β = e^{-2r}/|χ_m|` (Caves). -/
theorem addedNoise_squeezed (r : ℝ) :
    R.hbar * ‖χm‖ ≤ R.addedNoise ω χm 0 (Real.exp (2 * r)) (Real.exp (-(2 * r)))
      ∧ (R.addedNoise ω χm 0 (Real.exp (2 * r)) (Real.exp (-(2 * r))) = R.hbar * ‖χm‖
        ↔ R.strength ω * ‖χm‖ = Real.exp (-(2 * r))) := by
  have hβ := R.strength_pos ω
  have hh := R.hbar_pos
  set e := Real.exp (-(2 * r)) with he
  have he0 : 0 < e := Real.exp_pos _
  have hinv : Real.exp (2 * r) = e⁻¹ := by rw [he, Real.exp_neg, inv_inv]
  have key : R.addedNoise ω χm 0 (Real.exp (2 * r)) e - R.hbar * ‖χm‖
      = R.hbar * (R.strength ω * ‖χm‖ - e) ^ 2 / (2 * R.strength ω * e) := by
    rw [addedNoise_standard, hinv]
    field_simp
    ring
  refine ⟨sub_nonneg.1 (key ▸ by positivity), ?_⟩
  rw [← sub_eq_zero, key, div_eq_zero_iff,
    or_iff_left (mul_pos (mul_pos two_pos hβ) he0).ne', mul_eq_zero, or_iff_right hh.ne',
    sq_eq_zero_iff, sub_eq_zero]

/-- **The standard quantum limit**: with vacuum going in the added noise of the phase quadrature is
at least `ħ |χ_m|`. -/
theorem hbar_norm_le_addedNoise : R.hbar * ‖χm‖ ≤ R.addedNoise ω χm 0 1 1 := by
  simpa using (R.addedNoise_squeezed ω χm 0).1

/-- The limit is reached at one power of the light. -/
theorem exists_power_addedNoise_eq (hχ : χm ≠ 0) :
    ∃ α, ∃ hα : 0 < α, ({ R with amp := α, amp_pos := hα } : Readout).addedNoise ω χm 0 1 1
      = R.hbar * ‖χm‖ := by
  have hh := R.hbar_pos
  have hG := R.pull_pos
  have hκ := R.loss_pos
  have hc := norm_pos_iff.2 (R.cavity_ne_zero ω)
  have hx := norm_pos_iff.2 hχ
  set d := 2 * R.hbar * R.pull ^ 2 * R.loss * ‖R.cavity ω‖ ^ 2 * ‖χm‖ with hd
  have hd0 : 0 < d := by positivity
  refine ⟨√(1 / d), Real.sqrt_pos.2 (one_div_pos.2 hd0), ?_⟩
  set R' : Readout := { R with amp := √(1 / d), amp_pos := Real.sqrt_pos.2 (one_div_pos.2 hd0) }
  have hβ : R'.strength ω * ‖χm‖ = 1 := by
    have e : R'.strength ω * ‖χm‖ = d * (√(1 / d)) ^ 2 := by
      have h : R'.strength ω
          = 2 * R.hbar * R.pull ^ 2 * (√(1 / d)) ^ 2 * R.loss * ‖R.cavity ω‖ ^ 2 := rfl
      rw [h]
      linear_combination (-((√(1 / d)) ^ 2)) * hd
    rw [e, Real.sq_sqrt (one_div_nonneg.2 hd0.le), mul_one_div_cancel hd0.ne']
  have := (R'.addedNoise_squeezed ω χm 0).2.2 (by simpa using hβ)
  simpa using this

/-- **With correlations** (reading `Y + cot θ X`) the bound is `ħ |Im χ_m|`. -/
theorem hbar_abs_im_le_addedNoise (ct : ℝ) :
    R.hbar * |χm.im| ≤ R.addedNoise ω χm ct 1 1 := by
  have hβ := R.strength_pos ω
  have hh := R.hbar_pos
  set β := R.strength ω with hβd
  have h1 : (β * |χm.im|) ^ 2 ≤ ‖(β : ℂ) * χm + ct‖ ^ 2 := by
    have h := abs_im_le_norm ((β : ℂ) * χm + ct)
    rw [add_im, ofReal_im, add_zero, im_ofReal_mul, abs_mul, abs_of_pos hβ] at h
    exact pow_le_pow_left₀ (by positivity) h 2
  have key : R.hbar / (2 * β) * (1 + (β * |χm.im|) ^ 2) - R.hbar * |χm.im|
      = R.hbar * (β * |χm.im| - 1) ^ 2 / (2 * β) := by
    field_simp
    ring
  have h2 : 0 ≤ R.hbar * (β * |χm.im| - 1) ^ 2 / (2 * β) := by positivity
  rw [addedNoise_eq, ← hβd, mul_one]
  refine le_trans (sub_nonneg.1 (key ▸ h2)) ?_
  gcongr

/-- The bound with correlations is reached by choosing the quadrature and the power. -/
theorem exists_variational_eq (hχ : χm.im ≠ 0) :
    ∃ α, ∃ hα : 0 < α, ∃ ct : ℝ,
      ({ R with amp := α, amp_pos := hα } : Readout).addedNoise ω χm ct 1 1
        = R.hbar * |χm.im| := by
  have hh := R.hbar_pos
  have hG := R.pull_pos
  have hκ := R.loss_pos
  have hc := norm_pos_iff.2 (R.cavity_ne_zero ω)
  have hx := abs_pos.2 hχ
  set d := 2 * R.hbar * R.pull ^ 2 * R.loss * ‖R.cavity ω‖ ^ 2 * |χm.im| with hd
  have hd0 : 0 < d := by positivity
  refine ⟨√(1 / d), Real.sqrt_pos.2 (one_div_pos.2 hd0), ?_⟩
  set R' : Readout := { R with amp := √(1 / d), amp_pos := Real.sqrt_pos.2 (one_div_pos.2 hd0) }
  have hβ : R'.strength ω = 1 / |χm.im| := by
    have e : R'.strength ω * |χm.im| = d * (√(1 / d)) ^ 2 := by
      have h : R'.strength ω
          = 2 * R.hbar * R.pull ^ 2 * (√(1 / d)) ^ 2 * R.loss * ‖R.cavity ω‖ ^ 2 := rfl
      rw [h]
      linear_combination (-((√(1 / d)) ^ 2)) * hd
    rw [eq_div_iff hx.ne', e, Real.sq_sqrt (one_div_nonneg.2 hd0.le), mul_one_div_cancel hd0.ne']
  refine ⟨-(R'.strength ω * χm.re), ?_⟩
  have e : (R'.strength ω : ℂ) * χm + (-(R'.strength ω * χm.re) : ℝ)
      = ((R'.strength ω * χm.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp
  rw [addedNoise_eq, e, norm_mul, norm_I, mul_one, mul_one, norm_real, Real.norm_eq_abs, sq_abs,
    mul_pow, hβ, div_pow, one_pow, sq_abs, one_div_mul_cancel (pow_ne_zero 2 hχ)]
  have hR : R'.hbar = R.hbar := rfl
  rw [hR]
  field_simp
  ring

/-! ### The light that comes out -/

/-- The spectrum of the quadrature `cos θ X + sin θ Y` of the outgoing light, for vacuum going in
and no external force. -/
noncomputable def outputNoise (θ : ℝ) : ℝ :=
  ‖R.reflection ω * Real.cos θ + R.gain ω * Real.sin θ
      * (R.backActionCoeff ω χm)‖ ^ 2
    + ‖R.gain ω * Real.sin θ * R.imprecisionCoeff ω‖ ^ 2

theorem outputNoise_eq (θ : ℝ) :
    R.outputNoise ω χm θ
      = ‖(Real.cos θ : ℂ) + Real.sin θ * (R.strength ω * χm)‖ ^ 2 + Real.sin θ ^ 2 := by
  have hr : ‖R.reflection ω‖ = 1 := by
    have h := congrArg (‖·‖) (show R.gain ω * R.imprecisionCoeff ω = R.reflection ω from
      mul_div_cancel₀ _ (R.gain_ne_zero ω))
    have h2 : ‖R.gain ω‖ ^ 2 * ‖R.imprecisionCoeff ω‖ ^ 2 = 1 := by
      have hg : ‖R.gain ω‖ ^ 2 = 2 * R.strength ω / R.hbar := by
        simp only [gain, norm_mul, norm_real, Real.norm_eq_abs, RCLike.norm_ofNat,
          abs_of_pos R.pull_pos, abs_of_pos R.amp_pos, abs_of_nonneg (Real.sqrt_nonneg _)]
        have := R.hbar_pos.ne'
        rw [strength, mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt R.loss_pos.le]
        field_simp
      have := R.hbar_pos.ne'
      have := (R.strength_pos ω).ne'
      rw [hg, norm_sq_imprecisionCoeff]
      field_simp
    rw [← mul_pow, ← norm_mul, h] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  have e : R.gain ω * R.imprecisionCoeff ω = R.reflection ω :=
    mul_div_cancel₀ _ (R.gain_ne_zero ω)
  have e1 : R.reflection ω * Real.cos θ + R.gain ω * Real.sin θ * R.backActionCoeff ω χm
      = R.reflection ω * (Real.cos θ + Real.sin θ * (R.strength ω * χm)) := by
    rw [backActionCoeff_eq, ← e]
    ring
  have e2 : R.gain ω * Real.sin θ * R.imprecisionCoeff ω = R.reflection ω * Real.sin θ := by
    rw [← e]
    ring
  rw [outputNoise, e1, e2, norm_mul, norm_mul, hr, one_mul, one_mul, norm_real,
    Real.norm_eq_abs, sq_abs]

/-- **Ponderomotive squeezing**: if `Re χ_m ≠ 0`, some quadrature of the outgoing light is quieter
than the vacuum. -/
theorem exists_outputNoise_lt_one (hχ : χm.re ≠ 0) : ∃ θ, R.outputNoise ω χm θ < 1 := by
  have hβ := R.strength_pos ω
  set β := R.strength ω with hβd
  have hn : 0 < normSq χm := normSq_pos.2 fun h => hχ (by rw [h, zero_re])
  set t := -χm.re / (β * normSq χm) with ht
  refine ⟨Real.arctan t, ?_⟩
  set c := Real.cos (Real.arctan t) with hc
  have hc0 : 0 < c := Real.cos_arctan_pos t
  have hs : Real.sin (Real.arctan t) = t * c := by
    have := Real.tan_arctan t
    rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos t).ne'] at this
    exact this
  have hc2 : c ^ 2 * (1 + t ^ 2) = 1 := by
    rw [hc, Real.cos_sq_arctan, one_div_mul_cancel (by positivity)]
  have hnorm : ‖(c : ℂ) + (t * c : ℝ) * (β * χm)‖ ^ 2
      = c ^ 2 * (1 + 2 * t * β * χm.re + (t * β) ^ 2 * normSq χm) := by
    rw [← normSq_eq_norm_sq]
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_zero, zero_add]
    ring
  have hval : c ^ 2 * (1 + 2 * t * β * χm.re + (t * β) ^ 2 * normSq χm) + (t * c) ^ 2
      = 1 - c ^ 2 * (χm.re ^ 2 / normSq χm) := by
    have hβ' := hβ.ne'
    have hn' := hn.ne'
    have e : 2 * t * β * χm.re + (t * β) ^ 2 * normSq χm = -(χm.re ^ 2 / normSq χm) := by
      rw [ht]
      field_simp
      ring
    linear_combination hc2 + c ^ 2 * e
  have hpos : 0 < c ^ 2 * (χm.re ^ 2 / normSq χm) :=
    mul_pos (pow_pos hc0 2) (div_pos (by positivity) hn)
  rw [outputNoise_eq, ← hc, ← hβd, hs, hnorm, hval]
  linarith

end Readout

end PhysicsMath.Optics.Optomechanics
