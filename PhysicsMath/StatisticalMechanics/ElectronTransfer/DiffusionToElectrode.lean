module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.ComplexDecayingSolution
public import PhysicsMath.Mathematics.ErrorFunctionCalculus

/-!
# Diffusion to a flat electrode: Cottrell and Warburg

A flat electrode that consumes every particle, `c(0, t) = 0`, with `c = c₀` at the start:
`c = c₀ erf(x/√(4Dt))` solves the equation of diffusion, and the flux into the electrode is
`c₀ √(D/πt)` (Cottrell). For a small oscillation `e^{iωt}` the bounded concentration decays into
the solution, and the impedance is `β/√(iωD)` (Warburg), with the phase `-45°` at every frequency.
Without diffusion the circuit of Randles, `R_s + 1/(iωC + 1/R)`, lies on a circle.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **The equation of diffusion** in one dimension, with no field in the solution (a supporting
  salt), a flat electrode and an unlimited solution.
- **Cottrell**: the electrode consumes every particle that arrives (`c(0, t) = 0`).
- **Warburg**: a small oscillation; the potential of the electrode follows the concentration at
  its surface, `δV = β δc(0)` (Nernst's equilibrium, linearized; an **input**), and the current
  is the flux `-D ∂_x δc` at the surface. Time dependence `e^{iωt}` (`Circuits/Impedance.lean`
  uses the conjugate one).
- **Randles**: a resistance `R_s` in series with a capacitance `C` parallel to a resistance `R`.

## Main definitions
- `cottrellProfile`, `randlesImpedance`

## Main results
- `hasDerivAt_cottrellProfile_time`, `tendsto_cottrellProfile_initial`
- `hasDerivAt_cottrellProfile_surface`, `integral_cottrell_flux`: **Cottrell's law** and the
  amount consumed
- `hasDerivAt_oscillation`: the equation of the amplitude
- `warburg_solution`, `warburg_impedance`, `arg_warburgImpedance`: **Warburg's impedance**
- `norm_randlesImpedance_sub`: the circle

## References
- F. G. Cottrell, *Der Reststrom bei galvanischer Polarisation, betrachtet als ein
  Diffusionsproblem*, Z. Phys. Chem. **42U**, 385 (1903), doi 10.1515/zpch-1903-4229
- E. Warburg, *Ueber das Verhalten sogenannter unpolarisirbarer Elektroden gegen Wechselstrom*,
  Ann. Phys. **303**, 493 (1899), doi 10.1002/andp.18993030302
-/

@[expose] public section

open Real Set Filter MeasureTheory intervalIntegral PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.ElectronTransfer

variable {D c₀ t x β ω R Rs C : ℝ} {u u' : ℝ → ℂ}

/-! ### Cottrell -/

/-- **The concentration in front of an absorbing electrode**, `c₀ erf(x/√(4Dt))`. -/
noncomputable def cottrellProfile (D c₀ t x : ℝ) : ℝ := c₀ * erf (x / √(4 * D * t))

/-- The electrode consumes everything: the concentration vanishes at its surface. -/
theorem cottrellProfile_surface (D c₀ t : ℝ) : cottrellProfile D c₀ t 0 = 0 := by
  rw [cottrellProfile, zero_div, erf_zero, mul_zero]

theorem hasDerivAt_cottrellProfile_space (D c₀ t x : ℝ) :
    HasDerivAt (cottrellProfile D c₀ t)
      (c₀ * (2 / √π * exp (-(x / √(4 * D * t)) ^ 2) / √(4 * D * t))) x := by
  refine (((hasDerivAt_erf _).comp x ((hasDerivAt_id x).div_const (√(4 * D * t)))).const_mul
    c₀).congr_deriv ?_
  simp only [id_eq]
  ring

private theorem hasDerivAt_argument (hD : 0 < D) (ht : 0 < t) (x : ℝ) :
    HasDerivAt (fun t => x / √(4 * D * t)) (-(x / √(4 * D * t)) / (2 * t)) t := by
  have h4 : 0 < 4 * D * t := by positivity
  have hs : √(4 * D * t) ≠ 0 := (sqrt_pos.2 h4).ne'
  refine ((hasDerivAt_const t x).div (((hasDerivAt_id t).const_mul (4 * D)).sqrt h4.ne')
    hs).congr_deriv ?_
  have e : √(4 * D * t) ^ 2 = 4 * D * t := sq_sqrt h4.le
  have := ht.ne'
  simp only [id_eq]
  field_simp
  rw [e]
  ring

/-- **The profile obeys the equation of diffusion** `∂_t c = D ∂_x² c`: the derivative in time is
`D` times the derivative of `∂_x c`. -/
theorem hasDerivAt_cottrellProfile_time (hD : 0 < D) (ht : 0 < t) (c₀ x : ℝ) :
    ∃ d, HasDerivAt (fun x => c₀ * (2 / √π * exp (-(x / √(4 * D * t)) ^ 2) / √(4 * D * t)))
        d x ∧ HasDerivAt (fun τ => cottrellProfile D c₀ τ x) (D * d) t := by
  have h4 : 0 < 4 * D * t := by positivity
  have hs : √(4 * D * t) ≠ 0 := (sqrt_pos.2 h4).ne'
  have e : √(4 * D * t) ^ 2 = 4 * D * t := sq_sqrt h4.le
  have hd := ((((((hasDerivAt_id x).div_const (√(4 * D * t))).pow 2).neg.exp).const_mul
    (2 / √π)).div_const (√(4 * D * t))).const_mul c₀
  refine ⟨_, hd, (((hasDerivAt_erf _).comp t (hasDerivAt_argument hD ht x)).const_mul
    c₀).congr_deriv ?_⟩
  simp only [Pi.neg_apply, Pi.pow_apply, id_eq]
  generalize exp (-(x / √(4 * D * t)) ^ 2) = E
  generalize √(4 * D * t) = s at e hs ⊢
  have hD' : D = s ^ 2 / (4 * t) := by
    rw [e]
    field_simp
  rw [hD']
  have := ht.ne'
  push_cast
  field_simp
  ring

/-- At early times the concentration in front of the electrode is `c₀`. -/
theorem tendsto_cottrellProfile_initial (hD : 0 < D) (hx : 0 < x) (c₀ : ℝ) :
    Tendsto (fun t => cottrellProfile D c₀ t x) (𝓝[>] 0) (𝓝 c₀) := by
  have h0 : Tendsto (fun t => √(4 * D * t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun t => √(4 * D * t) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sqrt_pos.2 (mul_pos (mul_pos four_pos hD) ht)
  have h1 : Tendsto (fun t => x / √(4 * D * t)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.comp h0).const_mul_atTop hx
  have h2 := (tendsto_erf_atTop.comp h1).const_mul c₀
  rwa [mul_one] at h2

/-- **Cottrell's law**: the flux `D ∂_x c` into the electrode is `c₀ √(D/(πt))`. -/
theorem hasDerivAt_cottrellProfile_surface (hD : 0 < D) (ht : 0 < t) (c₀ : ℝ) :
    ∃ d, HasDerivAt (cottrellProfile D c₀ t) d 0 ∧ D * d = c₀ * √(D / (π * t)) := by
  refine ⟨_, hasDerivAt_cottrellProfile_space D c₀ t 0, ?_⟩
  have e : √(4 * D * t) = 2 * (√D * √t) := by
    rw [mul_assoc, sqrt_mul (by norm_num), sqrt_mul hD.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
      sqrt_sq (by norm_num)]
  have e' : √(D / (π * t)) = √D / (√π * √t) := by rw [sqrt_div hD.le, sqrt_mul pi_pos.le]
  have h1 : √D ≠ 0 := (sqrt_pos.2 hD).ne'
  have h2 : √t ≠ 0 := (sqrt_pos.2 ht).ne'
  have h3 : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  have h4 : √D ^ 2 = D := sq_sqrt hD.le
  rw [zero_div, e, e']
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, exp_zero, mul_one]
  field_simp
  rw [h4, mul_comm]

/-- **The amount that the electrode has consumed** up to the time `t` is `2 c₀ √(Dt/π)`. -/
theorem integral_cottrell_flux (hD : 0 ≤ D) (ht : 0 ≤ t) (c₀ : ℝ) :
    ∫ s in (0 : ℝ)..t, c₀ * √(D / (π * s)) = 2 * c₀ * √(D * t / π) := by
  have e : ∀ s ∈ uIcc 0 t, c₀ * √(D / (π * s)) = c₀ * √(D / π) * s ^ (-(1 / 2) : ℝ) := by
    intro s hs
    rw [uIcc_of_le ht] at hs
    rw [rpow_neg hs.1, ← sqrt_eq_rpow, ← div_div, sqrt_div (div_nonneg hD pi_pos.le),
      mul_assoc, div_eq_mul_inv]
  rw [integral_congr e, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)), show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
    zero_rpow (by norm_num), sub_zero, ← sqrt_eq_rpow, mul_div_right_comm D t,
    sqrt_mul (div_nonneg hD pi_pos.le)]
  ring

/-! ### Warburg -/

/-- The amplitude of an oscillation `u(x) e^{iωt}` of the concentration obeys the equation of
diffusion exactly if `D u'' = iω u`: the time derivative of `u e^{iωt}` is then `D u'' e^{iωt}`. -/
theorem hasDerivAt_oscillation {u'' : ℂ} (h : D * u'' = Complex.I * ω * u x) (t : ℝ) :
    HasDerivAt (fun t : ℝ => u x * Complex.exp (Complex.I * ω * t))
      (D * (u'' * Complex.exp (Complex.I * ω * t))) t := by
  refine ((((hasDerivAt_id t).ofReal_comp.const_mul (Complex.I * ω)).cexp).const_mul
    (u x)).congr_deriv ?_
  simp only [id_eq, Complex.ofReal_one, mul_one]
  linear_combination -Complex.exp (Complex.I * ω * t) * h

/-- The decay constant `√(ω/2D) (1 + i)` of the oscillation, a square root of `iω/D`. -/
noncomputable def warburgWaveNumber (D ω : ℝ) : ℂ := √(ω / (2 * D)) * (1 + Complex.I)

theorem sq_warburgWaveNumber (hD : 0 < D) (hω : 0 ≤ ω) :
    warburgWaveNumber D ω ^ 2 = Complex.I * ω / D := by
  have h : ((√(ω / (2 * D)) : ℝ) : ℂ) ^ 2 = ω / (2 * D) := by
    rw [← Complex.ofReal_pow, sq_sqrt (div_nonneg hω (by linarith))]
    push_cast
    ring
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  rw [warburgWaveNumber, mul_pow, h, add_sq, Complex.I_sq]
  field_simp
  ring

/-- **The bounded oscillation** decays into the solution: a bounded solution of `D u'' = iω u`
is `u(0) e^{-kx}` with `k = √(ω/2D)(1 + i)`. -/
theorem warburg_solution (hD : 0 < D) (hω : 0 < ω) {M : ℝ} (hu : ContinuousOn u (Ici 0))
    (hu' : ContinuousOn u' (Ici 0)) (h1 : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt u' (Complex.I * ω / D * u x) x)
    (hM : ∀ x, 0 ≤ x → ‖u x‖ ≤ M) (hx : 0 ≤ x) :
    u x = u 0 * Complex.exp (-(warburgWaveNumber D ω * x))
      ∧ u' x = -(warburgWaveNumber D ω * u x) := by
  have hk : 0 < (warburgWaveNumber D ω).re := by
    rw [warburgWaveNumber, Complex.re_ofReal_mul]
    simpa using sqrt_pos.2 (div_pos hω (by linarith : (0 : ℝ) < 2 * D))
  refine eq_mul_cexp_of_bounded hk hu hu' h1 (fun y hy => ?_) hM x hx
  rw [sq_warburgWaveNumber hD hω.le]
  exact h2 y hy

/-- **Warburg's impedance**: the ratio of the voltage `β u(0)` to the flux `-D u'(0)` is
`β (1 - i)/√(2ωD)`. -/
theorem warburg_impedance (hD : 0 < D) (hω : 0 < ω) {M : ℝ} (hu : ContinuousOn u (Ici 0))
    (hu' : ContinuousOn u' (Ici 0)) (h1 : ∀ x, 0 < x → HasDerivAt u (u' x) x)
    (h2 : ∀ x, 0 < x → HasDerivAt u' (Complex.I * ω / D * u x) x)
    (hM : ∀ x, 0 ≤ x → ‖u x‖ ≤ M) (h0 : u 0 ≠ 0) (β : ℝ) :
    β * u 0 / (-D * u' 0) = β / √(2 * ω * D) * (1 - Complex.I) := by
  have h := (warburg_solution hD hω hu hu' h1 h2 hM le_rfl).2
  have e : √(2 * ω * D) = 2 * D * √(ω / (2 * D)) := by
    have : 2 * ω * D = (2 * D) ^ 2 * (ω / (2 * D)) := by
      field_simp
    rw [this, sqrt_mul (sq_nonneg _), sqrt_sq (by linarith)]
  have hs : ((√(ω / (2 * D)) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (sqrt_pos.2 (div_pos hω (by linarith : (0 : ℝ) < 2 * D))).ne'
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD.ne'
  have hI : (1 : ℂ) + Complex.I ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  rw [h, warburgWaveNumber, e]
  push_cast
  field_simp
  linear_combination (β : ℂ) * Complex.I_sq

/-- **The phase of Warburg's impedance is `-45°`** at every frequency. -/
theorem arg_warburgImpedance (hD : 0 < D) (hω : 0 < ω) (hβ : 0 < β) :
    Complex.arg (β / √(2 * ω * D) * (1 - Complex.I)) = -(π / 4) := by
  have hr : 0 < β / √(2 * ω * D) := div_pos hβ (sqrt_pos.2 (by positivity))
  have e : (1 : ℂ) - Complex.I = √2 * (Complex.cos (-(π / 4) : ℝ)
      + Complex.sin (-(π / 4) : ℝ) * Complex.I) := by
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, cos_neg, sin_neg, cos_pi_div_four,
      sin_pi_div_four]
    have h2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, sq_sqrt zero_le_two, Complex.ofReal_ofNat]
    push_cast
    linear_combination (Complex.I / 2 - 1 / 2) * h2
  rw [← Complex.ofReal_div, e, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.arg_mul_cos_add_sin_mul_I (mul_pos hr (sqrt_pos.2 two_pos))]
  constructor <;> linarith [pi_pos]

/-! ### Randles -/

/-- **The impedance of Randles' circuit** without diffusion, `R_s + 1/(iωC + 1/R)`. -/
noncomputable def randlesImpedance (Rs R C ω : ℝ) : ℂ :=
  Rs + (Complex.I * ω * C + (R : ℂ)⁻¹)⁻¹

/-- **The circle**: for every frequency the impedance has the distance `R/2` from
`R_s + R/2`. -/
theorem norm_randlesImpedance_sub (hR : 0 < R) (Rs C ω : ℝ) :
    ‖randlesImpedance Rs R C ω - (Rs + R / 2)‖ = R / 2 := by
  set y : ℝ := ω * C * R with hy
  have hR' : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
  have hd : (1 : ℂ) + y * Complex.I ≠ 0 := fun h => by
    simpa using congrArg Complex.re h
  have e : randlesImpedance Rs R C ω - (Rs + R / 2)
      = (R / 2 : ℝ) * ((1 - y * Complex.I) / (1 + y * Complex.I)) := by
    have h : Complex.I * ω * C + (R : ℂ)⁻¹ = (1 + y * Complex.I) / R := by
      rw [hy]
      push_cast
      field_simp
      ring
    rw [randlesImpedance, h, inv_div]
    push_cast
    field_simp
    ring
  have hn : ‖(1 : ℂ) - y * Complex.I‖ = ‖(1 : ℂ) + y * Complex.I‖ := by
    rw [← Complex.norm_conj ((1 : ℂ) + y * Complex.I), map_add, map_mul, map_one,
      Complex.conj_ofReal, Complex.conj_I, mul_neg, sub_eq_add_neg]
  rw [e, norm_mul, norm_div, hn, div_self (norm_ne_zero_iff.2 hd), mul_one, Complex.norm_real,
    norm_of_nonneg (by linarith)]

end PhysicsMath.StatisticalMechanics.ElectronTransfer
