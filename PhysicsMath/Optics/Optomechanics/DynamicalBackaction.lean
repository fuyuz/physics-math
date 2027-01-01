module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import PhysicsMath.Optics.Optomechanics.Linearization

/-!
# Delay makes friction

The light follows a motion `x = Re (x̂ e^{-iωt})` of the mirror with the susceptibility of the
cavity `χ(ω) = 1/(κ/2 - i (ω + δ))`, that is, late. Its force is `Re (-2 m Ω Σ(ω) x̂ e^{-iωt})`
with the self-energy `Σ(ω) = -i g² (χ(ω) - χ̄(-ω))`, `g² = ħ G² |α₀|² / (2 m Ω)`. For weak
coupling the root `-iΩ` of the undamped mirror moves to `-i (Ω + Σ(Ω))` to first order in `g²`:
`Re Σ(Ω)` is the optical spring and `Γ_opt = -2 Im Σ(Ω)` is a damping,

`Γ_opt = g² κ (1/(κ²/4 + (δ + Ω)²) - 1/(κ²/4 + (δ - Ω)²))`.

It is positive for red and negative for blue detuning: **light cools or drives the mirror**.

## Physical assumptions
Those of `Linearization.lean`.

## Main definitions
- `cavitySusceptibility`, `selfEnergy`, `opticalDamping`, `Setup.couplingSq`

## Main results
- `Setup.charPoly_neg_I_mul`: `Σ` is the self-energy in the characteristic polynomial
- `Setup.tendsto_periodic_response`, `Setup.force_periodic_response`: the delayed light and force
- `Setup.exists_root_branch`: **the change of the frequency and the damping to first order**
- `opticalDamping_pos_iff`, `opticalDamping_le`, `opticalDamping_resonant_limit`,
  `abs_add_freq_le_of_opticalDamping_le`: **the best detuning of a good cavity is near `-Ω`**,
  where `Γ_opt → 4 g²/κ`
- `tendsto_opticalDamping_slow`: for a slow mirror `Γ_opt` is proportional to `-δ` and to the delay

## References
- M. Aspelmeyer, T. J. Kippenberg, F. Marquardt, *Cavity optomechanics*, Rev. Mod. Phys. 86, 1391
  (2014)
- I. Wilson-Rae, N. Nooshi, W. Zwerger, T. J. Kippenberg, *Theory of ground state cooling of a
  mechanical oscillator using dynamical backaction*, Phys. Rev. Lett. 99, 093901 (2007)
- F. Marquardt, J. P. Chen, A. A. Clerk, S. M. Girvin, *Quantum theory of cavity-assisted sideband
  cooling of mechanical motion*, Phys. Rev. Lett. 99, 093902 (2007)
-/

@[expose] public section

open Complex Set Filter PhysicsMath.Mathematics
open scoped Topology ComplexConjugate

namespace PhysicsMath.Optics.Optomechanics

/-- The response `χ(ω) = 1/(κ/2 - i (ω + δ))` of the light in the cavity. -/
noncomputable def cavitySusceptibility (κ δ ω : ℝ) : ℂ := 1 / (κ / 2 - I * (ω + δ))

/-- The self-energy `Σ(ω) = -i g² (χ(ω) - χ̄(-ω))` of the mirror. -/
noncomputable def selfEnergy (g2 κ δ ω : ℝ) : ℂ :=
  -I * g2 * (cavitySusceptibility κ δ ω - conj (cavitySusceptibility κ δ (-ω)))

/-- The damping that the light gives to a mirror of frequency `Ω`. -/
noncomputable def opticalDamping (g2 κ δ Ω : ℝ) : ℝ :=
  g2 * κ * (1 / (κ ^ 2 / 4 + (δ + Ω) ^ 2) - 1 / (κ ^ 2 / 4 + (δ - Ω) ^ 2))

variable {g2 κ δ Ω : ℝ}

private theorem denom_ne_zero (hκ : 0 < κ) (y : ℝ) : (κ / 2 - I * y : ℂ) ≠ 0 := fun h => by
  have := congrArg re h
  simp only [sub_re, div_ofNat_re, ofReal_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero,
    sub_self, sub_zero, zero_re] at this
  linarith

/-- `Σ(ω) = 2 g² δ / ((κ/2 - i ω)² + δ²)`. -/
theorem selfEnergy_eq (hκ : 0 < κ) (g2 δ ω : ℝ) :
    selfEnergy g2 κ δ ω = 2 * g2 * δ / ((κ / 2 - I * ω) ^ 2 + δ ^ 2) := by
  have h1 : (κ / 2 - I * (ω + δ) : ℂ) ≠ 0 := by exact_mod_cast denom_ne_zero hκ (ω + δ)
  have h2 : (κ / 2 - I * ω + I * δ : ℂ) ≠ 0 := by
    have := denom_ne_zero hκ (ω - δ)
    rwa [ofReal_sub, mul_sub, sub_sub_eq_add_sub, add_sub_right_comm] at this
  have e : conj (cavitySusceptibility κ δ (-ω)) = 1 / (κ / 2 - I * ω + I * δ) := by
    rw [cavitySusceptibility, map_div₀, map_one, map_sub, map_mul, map_add, map_div₀, conj_I,
      conj_ofReal, conj_ofReal, conj_ofReal, map_ofNat, ofReal_neg]
    ring_nf
  have e' : (κ / 2 - I * ω : ℂ) ^ 2 + δ ^ 2
      = (κ / 2 - I * (ω + δ)) * (κ / 2 - I * ω + I * δ) := by
    linear_combination (δ : ℂ) ^ 2 * I_sq
  rw [selfEnergy, e, cavitySusceptibility, e', div_sub_div _ _ h1 h2, mul_div_assoc']
  congr 1
  linear_combination (-2 * g2 * δ : ℂ) * I_sq

private theorem inv_denom_re_im (κ y : ℝ) :
    (1 / (κ / 2 - I * y : ℂ)).re = κ / 2 / (κ ^ 2 / 4 + y ^ 2)
      ∧ (1 / (κ / 2 - I * y : ℂ)).im = y / (κ ^ 2 / 4 + y ^ 2) := by
  have h : normSq (κ / 2 - I * y : ℂ) = κ ^ 2 / 4 + y ^ 2 := by
    have e : (κ / 2 - I * y : ℂ) = ((κ / 2 : ℝ) : ℂ) + ((-y : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [e, normSq_add_mul_I]
    ring
  rw [one_div, inv_re, inv_im, h]
  constructor <;> simp

/-- The damping is `-2 Im Σ(Ω)`. -/
theorem opticalDamping_eq_im (g2 κ δ Ω : ℝ) :
    opticalDamping g2 κ δ Ω = -2 * (selfEnergy g2 κ δ Ω).im := by
  have h1 := inv_denom_re_im κ (Ω + δ)
  have h2 := inv_denom_re_im κ (-Ω + δ)
  rw [ofReal_add] at h1 h2
  have e : (-Ω + δ) ^ 2 = (δ - Ω) ^ 2 := by ring
  have e' : (Ω + δ) ^ 2 = (δ + Ω) ^ 2 := by ring
  rw [selfEnergy, cavitySusceptibility, cavitySusceptibility]
  simp only [neg_mul, neg_im, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul,
    mul_zero, one_mul, sub_re, conj_re, zero_add, sub_self]
  rw [h1.1, h2.1, e, e', opticalDamping]
  ring

/-- The shift of the frequency of the mirror, `Re Σ(Ω)`. -/
theorem selfEnergy_re (g2 κ δ Ω : ℝ) :
    (selfEnergy g2 κ δ Ω).re = g2 * ((δ + Ω) / (κ ^ 2 / 4 + (δ + Ω) ^ 2)
      + (δ - Ω) / (κ ^ 2 / 4 + (δ - Ω) ^ 2)) := by
  have h1 := inv_denom_re_im κ (Ω + δ)
  have h2 := inv_denom_re_im κ (-Ω + δ)
  rw [ofReal_add] at h1 h2
  rw [selfEnergy, cavitySusceptibility, cavitySusceptibility]
  simp only [neg_mul, neg_re, mul_im, mul_re, I_re, I_im, ofReal_re, ofReal_im, zero_mul,
    mul_zero, one_mul, sub_re, sub_im, conj_im, zero_add, sub_self, sub_neg_eq_add,
    zero_sub, neg_neg]
  rw [h1.2, h2.2]
  ring

/-! ### Signs and the best detuning -/

theorem opticalDamping_eq_div (hκ : 0 < κ) (g2 δ Ω : ℝ) :
    opticalDamping g2 κ δ Ω = -4 * g2 * κ * δ * Ω
      / ((κ ^ 2 / 4 + (δ + Ω) ^ 2) * (κ ^ 2 / 4 + (δ - Ω) ^ 2)) := by
  have h1 : 0 < κ ^ 2 / 4 + (δ + Ω) ^ 2 := by positivity
  have h2 : 0 < κ ^ 2 / 4 + (δ - Ω) ^ 2 := by positivity
  rw [opticalDamping, div_sub_div _ _ h1.ne' h2.ne', mul_div_assoc']
  congr 1
  ring

/-- **Light damps the mirror exactly for red detuning.** -/
theorem opticalDamping_pos_iff (hg : 0 < g2) (hκ : 0 < κ) (hΩ : 0 < Ω) :
    0 < opticalDamping g2 κ δ Ω ↔ δ < 0 := by
  have h1 : 0 < κ ^ 2 / 4 + (δ + Ω) ^ 2 := by positivity
  have h2 : 0 < κ ^ 2 / 4 + (δ - Ω) ^ 2 := by positivity
  have hc : 0 < 4 * g2 * κ * Ω := by positivity
  have e : -4 * g2 * κ * δ * Ω = 4 * g2 * κ * Ω * -δ := by ring
  rw [opticalDamping_eq_div hκ, div_pos_iff_of_pos_right (mul_pos h1 h2), e,
    mul_pos_iff_of_pos_left hc, neg_pos]

/-- No detuning gives more damping than `4 g²/κ`. -/
theorem opticalDamping_le (hg : 0 ≤ g2) (hκ : 0 < κ) (δ Ω : ℝ) :
    opticalDamping g2 κ δ Ω ≤ 4 * g2 / κ := by
  have h1 : 1 / (κ ^ 2 / 4 + (δ + Ω) ^ 2) ≤ 1 / (κ ^ 2 / 4) :=
    one_div_le_one_div_of_le (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
  have h2 : 0 ≤ 1 / (κ ^ 2 / 4 + (δ - Ω) ^ 2) := by positivity
  have e : 4 * g2 / κ = g2 * κ * (1 / (κ ^ 2 / 4)) := by field_simp
  rw [e, opticalDamping]
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hg hκ.le)

/-- The damping at the detuning `δ = -Ω`. -/
theorem opticalDamping_resonant (hκ : 0 < κ) (g2 Ω : ℝ) :
    opticalDamping g2 κ (-Ω) Ω = g2 * κ * (64 * Ω ^ 2 / (κ ^ 2 * (κ ^ 2 + 16 * Ω ^ 2))) := by
  have h1 : κ ^ 2 + 16 * Ω ^ 2 ≠ 0 := by positivity
  have h2 : κ ^ 2 / 4 + (-Ω - Ω) ^ 2 = (κ ^ 2 + 16 * Ω ^ 2) / 4 := by ring
  rw [opticalDamping, neg_add_cancel, h2]
  congr 1
  field_simp
  ring

/-- In a good cavity the damping at `δ = -Ω` approaches the bound `4 g²/κ`. -/
theorem opticalDamping_resonant_limit (hg : g2 ≠ 0) (hΩ : Ω ≠ 0) :
    Tendsto (fun κ => κ * opticalDamping g2 κ (-Ω) Ω / g2) (𝓝[>] 0) (𝓝 4) := by
  have h : Tendsto (fun κ : ℝ => 64 * Ω ^ 2 / (κ ^ 2 + 16 * Ω ^ 2)) (𝓝[>] 0) (𝓝 4) := by
    have h0 : (0 : ℝ) ^ 2 + 16 * Ω ^ 2 ≠ 0 := by positivity
    have e : (4 : ℝ) = 64 * Ω ^ 2 / ((0 : ℝ) ^ 2 + 16 * Ω ^ 2) := by
      field_simp
      ring
    rw [e]
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    exact continuousAt_const.div (by fun_prop) h0
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  rw [mem_Ioi] at hκ
  rw [opticalDamping_resonant hκ]
  field_simp

/-- **Every detuning that damps at least as much as `δ = -Ω` is within `κ²/(8Ω)` of it.** -/
theorem abs_add_freq_le_of_opticalDamping_le (hg : 0 < g2) (hκ : 0 < κ) (hΩ : 0 < Ω)
    (h : opticalDamping g2 κ (-Ω) Ω ≤ opticalDamping g2 κ δ Ω) :
    |δ + Ω| ≤ κ ^ 2 / (8 * Ω) := by
  have h1 : 0 < κ ^ 2 / 4 + (δ + Ω) ^ 2 := by positivity
  have h2 : opticalDamping g2 κ δ Ω ≤ g2 * κ * (1 / (κ ^ 2 / 4 + (δ + Ω) ^ 2)) := by
    unfold opticalDamping
    refine mul_le_mul_of_nonneg_left (sub_le_self _ ?_) (mul_nonneg hg.le hκ.le)
    positivity
  rw [opticalDamping_resonant hκ] at h
  have h3 := le_of_mul_le_mul_left (h.trans h2) (mul_pos hg hκ)
  rw [div_le_div_iff₀ (by positivity) h1, one_mul] at h3
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [div_pow, le_div_iff₀ (by positivity)]
  have e : κ ^ 2 * (κ ^ 2 + 16 * Ω ^ 2) = (κ ^ 2) ^ 2 + 64 * Ω ^ 2 * (κ ^ 2 / 4) := by ring
  rw [e, mul_add] at h3
  linear_combination h3

/-- **A slow mirror**: the damping is proportional to `Ω`, to `-δ` and to the delay
`κ/(κ²/4 + δ²)` of the light. With `g² Ω` independent of `Ω` it has a finite limit. -/
theorem tendsto_opticalDamping_slow (hκ : 0 < κ) (g2 δ : ℝ) :
    Tendsto (fun Ω => opticalDamping g2 κ δ Ω / Ω) (𝓝[≠] 0)
      (𝓝 (-4 * g2 * δ / (κ ^ 2 / 4 + δ ^ 2) * (κ / (κ ^ 2 / 4 + δ ^ 2)))) := by
  have h : Tendsto (fun Ω : ℝ => -4 * g2 * κ * δ
        / ((κ ^ 2 / 4 + (δ + Ω) ^ 2) * (κ ^ 2 / 4 + (δ - Ω) ^ 2))) (𝓝[≠] 0)
      (𝓝 (-4 * g2 * δ / (κ ^ 2 / 4 + δ ^ 2) * (κ / (κ ^ 2 / 4 + δ ^ 2)))) := by
    have h0 : 0 < κ ^ 2 / 4 + δ ^ 2 := by positivity
    have e : -4 * g2 * δ / (κ ^ 2 / 4 + δ ^ 2) * (κ / (κ ^ 2 / 4 + δ ^ 2))
        = -4 * g2 * κ * δ / ((κ ^ 2 / 4 + (δ + 0) ^ 2) * (κ ^ 2 / 4 + (δ - 0) ^ 2)) := by
      rw [add_zero, sub_zero, div_mul_div_comm]
      congr 1
      ring
    rw [e]
    refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
    refine continuousAt_const.div (by fun_prop) ?_
    rw [add_zero, sub_zero]
    exact (mul_pos h0 h0).ne'
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with Ω hΩ
  rw [opticalDamping_eq_div hκ, div_right_comm, mul_div_cancel_right₀ _ hΩ]

/-! ### The self-energy in the equations of motion -/

namespace Setup

variable (S : Setup) (α₀ : ℂ) (δ : ℝ)

/-- The square `g² = ħ G² |α₀|² / (2 m Ω)` of the coupling enhanced by the field. -/
noncomputable def couplingSq : ℝ := S.hbar * S.pull ^ 2 * ‖α₀‖ ^ 2 / (2 * S.mass * S.freq)

theorem stiffness_eq_couplingSq : S.stiffness α₀ δ = 4 * S.couplingSq α₀ * S.freq * δ := by
  have := S.mass_pos.ne'
  have := S.freq_pos.ne'
  rw [stiffness, couplingSq]
  field_simp
  ring

/-- **The characteristic polynomial at `z = -iω`** is the equation of the mirror with the
self-energy, `Ω² - ω² - i Γ ω + 2 Ω Σ(ω) = 0`, times the denominator of the light. -/
theorem charPoly_neg_I_mul (ω : ℝ) :
    S.charPoly α₀ δ (-I * ω) = ((S.loss / 2 - I * ω) ^ 2 + δ ^ 2)
      * (S.freq ^ 2 - ω ^ 2 - I * S.damping * ω
        + 2 * S.freq * selfEnergy (S.couplingSq α₀) S.loss δ ω) := by
  have hκ := S.loss_pos
  have hD : (S.loss / 2 - I * ω : ℂ) ^ 2 + δ ^ 2 ≠ 0 := by
    have e : (S.loss / 2 - I * ω : ℂ) ^ 2 + δ ^ 2
        = (S.loss / 2 - I * (ω + δ : ℝ)) * (S.loss / 2 - I * (ω - δ : ℝ)) := by
      push_cast
      linear_combination (δ : ℂ) ^ 2 * I_sq
    rw [e]
    exact mul_ne_zero (denom_ne_zero hκ _) (denom_ne_zero hκ _)
  rw [selfEnergy_eq hκ, charPoly, stiffness_eq_couplingSq]
  have e : -I * (ω : ℂ) + S.loss / 2 = S.loss / 2 - I * ω := by ring
  rw [e]
  set D : ℂ := (S.loss / 2 - I * ω) ^ 2 + δ ^ 2 with hDdef
  rw [mul_add D, show D * (2 * S.freq * (2 * S.couplingSq α₀ * δ / D))
    = 4 * S.couplingSq α₀ * S.freq * δ by field_simp; ring]
  push_cast
  linear_combination (ω ^ 2 * D : ℂ) * I_sq

private theorem neg_I_mul_re (ω : ℝ) : -(S.loss / 2) < (-I * ω).re := by
  have e : (-I * (ω : ℂ)).re = 0 := by simp
  linarith [S.loss_pos]

/-- The equation of the light for a given periodic motion of the mirror has a periodic solution,
`drivenField`, and **every solution tends to it**. -/
theorem tendsto_periodic_response (ω : ℝ) (xh : ℂ) {c : ℝ → ℂ}
    (h : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt c
      ((I * δ - S.loss / 2) * c t + I * S.pull * α₀ * (xh * exp (-I * ω * t)).re) (Ici 0) t) :
    (∀ t, HasDerivAt (S.drivenField α₀ δ (-I * ω) xh)
        ((I * δ - S.loss / 2) * S.drivenField α₀ δ (-I * ω) xh t
          + I * S.pull * α₀ * (xh * exp (-I * ω * t)).re) t)
      ∧ Tendsto (fun t => c t - S.drivenField α₀ δ (-I * ω) xh t) atTop (𝓝 0) := by
  have hz := S.neg_I_mul_re ω
  have hz' : -(S.loss / 2) < (conj (-I * (ω : ℂ))).re := by rwa [conj_re]
  have d1 : -I * (ω : ℂ) + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz (-δ)
  have d2 : conj (-I * (ω : ℂ)) + S.loss / 2 - I * δ ≠ 0 := by
    simpa [sub_eq_add_neg] using S.response_denom_ne_zero hz' (-δ)
  have hd := S.hasDerivAt_drivenField α₀ δ d1 d2 xh
  refine ⟨hd, ?_⟩
  have hdec : (I * δ - S.loss / 2 : ℂ).re < 0 := by
    simp only [sub_re, mul_re, I_re, zero_mul, I_im, ofReal_im, mul_zero, sub_self,
      div_ofNat_re, ofReal_re, zero_sub]
    linarith [S.loss_pos]
  refine tendsto_zero_of_forced hdec (f := fun _ => 0) (fun t ht => ?_) tendsto_const_nhds
  exact ((h t ht).sub (hd t).hasDerivWithinAt).congr_deriv (by ring)

/-- **The force of the delayed light** is `Re (-2 m Ω Σ(ω) x̂ e^{-iωt})`. -/
theorem force_periodic_response (ω : ℝ) (xh : ℂ) (t : ℝ) :
    S.hbar * S.pull * (2 * (conj α₀ * S.drivenField α₀ δ (-I * ω) xh t).re)
      = (-(2 * S.mass * S.freq * selfEnergy (S.couplingSq α₀) S.loss δ ω)
          * (xh * exp (-I * ω * t))).re := by
  rw [S.force_drivenField α₀ δ (S.neg_I_mul_re ω), selfEnergy_eq S.loss_pos,
    stiffness_eq_couplingSq, show -I * (ω : ℂ) + S.loss / 2 = S.loss / 2 - I * ω by ring]
  congr 2
  push_cast
  ring

/-- **Weak coupling**: with `s = g²` the root `-iΩ` of the undamped mirror moves to
`-i (Ω + s Σ₁(Ω)) + o(s)`, where `Σ₁` is the self-energy for `g² = 1`. So the frequency changes by
`Re Σ(Ω)` and the amplitude decays at the rate `Γ_opt/2`. -/
theorem exists_root_branch :
    ∃ r : ℝ → ℂ, r 0 = -I * S.freq
      ∧ (∀ᶠ s in 𝓝 (0 : ℝ), (r s ^ 2 + S.freq ^ 2) * ((r s + S.loss / 2) ^ 2 + δ ^ 2)
          + (4 * s * S.freq * δ : ℝ) = 0)
      ∧ HasDerivAt r (-I * selfEnergy 1 S.loss δ S.freq) 0 := by
  have hκ := S.loss_pos
  set z₀ : ℂ := -I * S.freq with hz₀
  have h0 : z₀ ^ 2 + S.freq ^ 2 = 0 := by
    rw [hz₀]
    linear_combination (S.freq : ℂ) ^ 2 * I_sq
  rcases eq_or_ne δ 0 with hδ | hδ
  · refine ⟨fun _ => z₀, rfl, Eventually.of_forall fun s => by simp [h0, hδ], ?_⟩
    rw [selfEnergy_eq hκ, hδ]
    simpa using hasDerivAt_const (0 : ℝ) z₀
  have hΩ : (S.freq : ℂ) ≠ 0 := ofReal_ne_zero.2 S.freq_pos.ne'
  have hδ' : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ
  set D : ℂ := (z₀ + S.loss / 2) ^ 2 + δ ^ 2 with hD
  have hD' : D = (S.loss / 2 - I * S.freq) ^ 2 + δ ^ 2 := by
    rw [hD, hz₀]
    ring
  have hD0 : D ≠ 0 := by
    have e : D = (S.loss / 2 - I * (S.freq + δ : ℝ)) * (S.loss / 2 - I * (S.freq - δ : ℝ)) := by
      rw [hD']
      push_cast
      linear_combination (δ : ℂ) ^ 2 * I_sq
    rw [e]
    exact mul_ne_zero (denom_ne_zero hκ _) (denom_ne_zero hκ _)
  -- the coupling as a function of the root
  set F : ℂ → ℂ := fun z => -((z ^ 2 + S.freq ^ 2) * ((z + S.loss / 2) ^ 2 + δ ^ 2))
    / (4 * S.freq * δ) with hF
  have hF0 : F z₀ = 0 := by simp [hF, h0]
  set F' : ℂ := -(2 * z₀ * D) / (4 * S.freq * δ) with hF'
  have hFd : HasStrictDerivAt F F' z₀ := by
    have h1 := (hasStrictDerivAt_pow 2 z₀).add_const ((S.freq : ℂ) ^ 2)
    have h2 := (((hasStrictDerivAt_id z₀).add_const ((S.loss : ℂ) / 2)).pow 2).add_const
      ((δ : ℂ) ^ 2)
    refine ((h1.mul h2).neg.div_const (4 * S.freq * δ)).congr_deriv ?_
    rw [hF', h0, zero_mul, add_zero, hD]
    simp
  have hF'0 : F' ≠ 0 := by
    have : z₀ ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) hΩ
    rw [hF']
    exact div_ne_zero (neg_ne_zero.2 (mul_ne_zero (mul_ne_zero two_ne_zero this) hD0))
      (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hΩ) hδ')
  set G := hFd.localInverse F F' z₀ hF'0 with hG
  have hG0 : G 0 = z₀ := by
    rw [← hF0]
    exact (hFd.hasStrictFDerivAt_equiv hF'0).localInverse_apply_image
  have hGd : HasDerivAt G F'⁻¹ 0 := by
    rw [← hF0]
    exact (hFd.to_localInverse hF'0).hasDerivAt
  have hGr : ∀ᶠ w in 𝓝 (0 : ℂ), F (G w) = w := by
    rw [← hF0]
    exact (hFd.hasStrictFDerivAt_equiv hF'0).eventually_right_inverse
  refine ⟨fun s => G s, by simpa using hG0, ?_, ?_⟩
  · have ht : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using continuous_ofReal.tendsto (0 : ℝ)
    filter_upwards [ht.eventually hGr] with s hs
    have hs' : -((G s ^ 2 + S.freq ^ 2) * ((G s + S.loss / 2) ^ 2 + δ ^ 2))
        = s * (4 * S.freq * δ) :=
      (div_eq_iff (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℂ) ≠ 0) hΩ) hδ')).1 hs
    push_cast
    linear_combination -hs'
  · have h := HasDerivAt.comp_ofReal (z := 0) (e := G) (e' := F'⁻¹) (by simpa using hGd)
    refine h.congr_deriv ?_
    rw [selfEnergy_eq hκ, ← hD', hF', hz₀]
    push_cast
    field_simp
    linear_combination (4 : ℂ) * I_sq

end Setup

end PhysicsMath.Optics.Optomechanics
