module

public import PhysicsMath.CondensedMatter.Semiconductors.Junctions.Diffusion

/-!
# Shockley's diode

A forward voltage `V` raises the density of the minority carriers at the edges of the depletion
layer by `e^{eV/T}`: holes on the n side, `p(0) = p₀ e^{eV/T}` with `p₀ = n_i²/N_d`, and electrons
on the p side with `n₀ = n_i²/N_a`. They diffuse into the neutral regions and recombine there.
Without recombination in the layer the current is the sum of the two diffusion currents at its
edges, **Shockley's equation**

`j = j_s (e^{eV/T} - 1)`, `j_s = e n_i² (D_p/(L_p N_d) + D_n/(L_n N_a))`.

Hence `j ≥ -j_s`, a diode only produces heat (`jV ≥ 0`), it rectifies, `j(V)/(-j(-V)) = e^{eV/T}`,
and its conductance is `(e/T)(j + j_s)`. For two independent Poisson streams of charges `e` with
the mean currents `j_s e^{eV/T}` and `j_s` the noise `2e (j + 2 j_s)` is `4 T G` at `V = 0`: shot
noise becomes the thermal noise of Johnson and Nyquist.

## Physical assumptions
- Equilibrium across the depletion layer, `p(0) = p₀ e^{eV/T}` (its error is given by
  `electron_disturbance` in `Equilibrium.lean`), and no recombination in the layer: inputs.
- Diffusion and recombination in the neutral regions (`Diffusion.lean`), with contacts far away.
- Each of the two streams that the current consists of is a Poisson process, independent of the
  other one, and the noise of a Poisson stream of the mean current `I` is `2 e I` (Schottky's
  formula): inputs.

## Main results
- `shockley_equation`
- `contact_current`: with a contact at the distance `d` the factor `coth(d/L)`
- `neg_saturation_le_diodeCurrent`, `diodeCurrent_mul_nonneg`, `diodeCurrent_rectification`,
  `hasDerivAt_diodeCurrent`
- `shotNoise_diode`, `shotNoise_zero_voltage`

## References
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Set

/-- The saturation current `j_s = e n_i² (D_p/(L_p N_d) + D_n/(L_n N_a))`. -/
noncomputable def saturationCurrent (e ni Dp Lp Nd Dn Ln Na : ℝ) : ℝ :=
  e * ni ^ 2 * (Dp / (Lp * Nd) + Dn / (Ln * Na))

/-- Shockley's current `j_s (e^{eV/T} - 1)`. -/
noncomputable def diodeCurrent (e T js V : ℝ) : ℝ := js * (exp (e * V / T) - 1)

/-- **Shockley's equation.** The holes on the n side and the electrons on the p side (both counted
from their edge of the depletion layer, `x ≥ 0`) solve the diffusion equations and are bounded,
and at the edge their densities are raised by `e^{eV/T}`. The current `e D_p (-p'(0)) +
e D_n (-n'(0))` is `j_s (e^{eV/T} - 1)`. -/
theorem shockley_equation {e T V ni Dp Lp Nd Dn Ln Na Mp Mn : ℝ} (hLp : 0 < Lp) (hLn : 0 < Ln)
    {p p' n n' : ℝ → ℝ}
    (hp : IsDiffusionSolution Lp (ni ^ 2 / Nd) (Ici 0) p p')
    (hn : IsDiffusionSolution Ln (ni ^ 2 / Na) (Ici 0) n n')
    (hp0 : p 0 = ni ^ 2 / Nd * exp (e * V / T)) (hn0 : n 0 = ni ^ 2 / Na * exp (e * V / T))
    (hMp : ∀ x ∈ Ici (0 : ℝ), |p x| ≤ Mp) (hMn : ∀ x ∈ Ici (0 : ℝ), |n x| ≤ Mn) :
    e * Dp * -p' 0 + e * Dn * -n' 0
      = diodeCurrent e T (saturationCurrent e ni Dp Lp Nd Dn Ln Na) V := by
  rw [halfLine_current hLp hp hp0 hMp, halfLine_current hLn hn hn0 hMn, diodeCurrent,
    saturationCurrent]
  ring

/-- **A contact at the distance `d`**, where the density is the equilibrium one, gives the factor
`coth(d/L)`. -/
theorem contact_current {L p0 v d D : ℝ} (hL : 0 < L) (hd : 0 < d) {p p' : ℝ → ℝ}
    (hp : IsDiffusionSolution L p0 (Icc 0 d) p p') (h0 : p 0 = p0 * exp v) (h1 : p d = p0) :
    D * -p' 0 = D * (p0 * (exp v - 1)) / L * (cosh (d / L) / sinh (d / L)) := by
  rw [interval_current_left hL hd hp h0 h1, sub_self, sub_zero]
  ring

variable {e T js V : ℝ}

theorem neg_saturation_le_diodeCurrent (hjs : 0 ≤ js) (e T V : ℝ) :
    -js ≤ diodeCurrent e T js V := by
  unfold diodeCurrent
  nlinarith [mul_nonneg hjs (exp_pos (e * V / T)).le]

/-- **A diode produces heat and no work**: `j V ≥ 0`. -/
theorem diodeCurrent_mul_nonneg (he : 0 ≤ e) (hT : 0 ≤ T) (hjs : 0 ≤ js) (V : ℝ) :
    0 ≤ diodeCurrent e T js V * V := by
  have h : 0 ≤ (exp (e * V / T) - 1) * V := by
    rcases le_total 0 V with h | h
    · exact mul_nonneg (sub_nonneg.2 (one_le_exp (by positivity))) h
    · refine mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (exp_le_one_iff.2 ?_)) h
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos he h) hT
  unfold diodeCurrent
  rw [mul_assoc]
  exact mul_nonneg hjs h

/-- **Rectification**: the forward current is `e^{eV/T}` times the current in the reverse
direction. -/
theorem diodeCurrent_rectification (he : e ≠ 0) (hT : T ≠ 0) (hjs : js ≠ 0) (hV : V ≠ 0) :
    diodeCurrent e T js V / -diodeCurrent e T js (-V) = exp (e * V / T) := by
  have h : e * V / T ≠ 0 := div_ne_zero (mul_ne_zero he hV) hT
  have h1 : exp (e * V / T) - 1 ≠ 0 := sub_ne_zero.2 (mt (exp_eq_one_iff _).1 h)
  have h2 : (1 : ℝ) - (exp (e * V / T))⁻¹ ≠ 0 := by
    rw [sub_ne_zero, ne_comm, inv_ne_one]
    exact mt (exp_eq_one_iff _).1 h
  have h3 := (exp_pos (e * V / T)).ne'
  rw [diodeCurrent, diodeCurrent, show e * -V / T = -(e * V / T) by ring, exp_neg,
    div_eq_iff (neg_ne_zero.2 (mul_ne_zero hjs (by
      rw [sub_ne_zero, inv_ne_one]; exact mt (exp_eq_one_iff _).1 h)))]
  field_simp
  ring

/-- **The conductance** `dj/dV = (e/T)(j + j_s)`. -/
theorem hasDerivAt_diodeCurrent (e T js V : ℝ) :
    HasDerivAt (diodeCurrent e T js) (e / T * (diodeCurrent e T js V + js)) V := by
  have h := ((((hasDerivAt_id V).const_mul e).div_const T).exp.sub_const 1).const_mul js
  refine h.congr_deriv ?_
  unfold diodeCurrent
  simp only [id_eq]
  ring

/-- The shot noise `2e (I₁ + I₂)` of two independent Poisson streams of charges `e` with the mean
currents `I₁` and `I₂`. -/
def shotNoise (e I1 I2 : ℝ) : ℝ := 2 * e * (I1 + I2)

/-- The noise of the diode is `2e (j + 2 j_s)`. -/
theorem shotNoise_diode (e T js V : ℝ) :
    shotNoise e (js * exp (e * V / T)) js = 2 * e * (diodeCurrent e T js V + 2 * js) := by
  unfold shotNoise diodeCurrent
  ring

/-- **Without voltage the shot noise is the thermal noise** `4 T G` of Johnson and Nyquist. -/
theorem shotNoise_zero_voltage (hT : T ≠ 0) (e js : ℝ) :
    shotNoise e (js * exp (e * 0 / T)) js = 4 * T * deriv (diodeCurrent e T js) 0 := by
  rw [(hasDerivAt_diodeCurrent e T js 0).deriv, shotNoise, diodeCurrent, mul_zero, zero_div,
    exp_zero]
  field_simp
  ring

end PhysicsMath.CondensedMatter.Semiconductors
