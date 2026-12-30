module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.QuantumMechanics.PotentialScattering.EffectiveRange

/-!
# Resonances: the formula of Breit and Wigner

Let `δ(E)` be the phase shift as a function of the energy and let `cot δ` have a simple zero at
`E_r` with the derivative `-2/Γ`. Then near `E_r` the cross section is

`σ = (4π/k²) (Γ/2)² / ((E - E_r)² + (Γ/2)²)`,

exactly if `cot δ` is linear, and in general up to a relative error `o((E - E_r)²)`. (The ratio of
the two sides tends to `1` already because both factors do; the statement about the second order
is the one that fixes `Γ`.) The maximum `4π/k²` does not depend on the potential. The time delay
at the resonance is `2ħ dδ/dE = 4ħ/Γ`.

## Physical assumptions
Those of `RegularSolution.lean`. The results hold for any function `δ`; for a potential take
`δ(E) = P.phase (√(2mE)/ħ)`.

## Main results
- `sWaveCrossSection_le`, `sWaveCrossSection_eq_iff`: the unitarity limit
- `sWaveCrossSection_eq_breitWigner`: the formula for a linear `cot δ`
- `tendsto_breitWigner`: the formula near a resonance
- `resonance_deriv_phase`: `dδ/dE = 2/Γ`

## References
- G. Breit, E. Wigner, *Capture of Slow Neutrons*, Phys. Rev. **49**, 519 (1936)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §134
-/

@[expose] public section

open Real Filter
open scoped Topology

namespace PhysicsMath.QuantumMechanics.PotentialScattering

/-- **The unitarity limit** of the s-wave: `σ ≤ 4π/k²`. -/
theorem sWaveCrossSection_le (k δ : ℝ) : sWaveCrossSection k δ ≤ 4 * π / k ^ 2 :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) (sin_sq_le_one δ))
    (sq_nonneg k)

theorem sWaveCrossSection_eq_iff {k δ : ℝ} (hk : k ≠ 0) :
    sWaveCrossSection k δ = 4 * π / k ^ 2 ↔ cos δ = 0 := by
  rw [sWaveCrossSection, div_left_inj₀ (pow_ne_zero 2 hk),
    mul_eq_left₀ (by positivity : (4 : ℝ) * π ≠ 0), sin_sq, sub_eq_self, sq_eq_zero_iff]

/-- `sin² δ = 1/(1 + cot² δ)`. -/
private theorem sin_sq_eq_inv {δ : ℝ} (h : sin δ ≠ 0) : sin δ ^ 2 = (1 + cot δ ^ 2)⁻¹ := by
  have e : 1 + cot δ ^ 2 = (sin δ ^ 2)⁻¹ := by
    rw [cot_eq_cos_div_sin, div_pow]
    field_simp
    linear_combination sin_sq_add_cos_sq δ
  rw [e, inv_inv]

/-- **The formula of Breit and Wigner**, exact if `cot δ` is linear in the energy. -/
theorem sWaveCrossSection_eq_breitWigner {k δ E Er Γ : ℝ} (hΓ : Γ ≠ 0) (hs : sin δ ≠ 0)
    (h : cot δ = -(2 * (E - Er) / Γ)) :
    sWaveCrossSection k δ
      = 4 * π / k ^ 2 * ((Γ / 2) ^ 2 / ((E - Er) ^ 2 + (Γ / 2) ^ 2)) := by
  have hpos : 0 < (E - Er) ^ 2 + (Γ / 2) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (div_ne_zero hΓ two_ne_zero))
  have e : sin δ ^ 2 = (Γ / 2) ^ 2 / ((E - Er) ^ 2 + (Γ / 2) ^ 2) := by
    rw [sin_sq_eq_inv hs, h, eq_div_iff hpos.ne', inv_mul_eq_iff_eq_mul₀ (by positivity)]
    field_simp
    ring
  rw [sWaveCrossSection, e]
  ring

/-- **Near a resonance** the cross section follows the curve of Breit and Wigner up to a relative
error `o((E - E_r)²)`. -/
theorem tendsto_breitWigner {δ : ℝ → ℝ} {Er Γ : ℝ} (hΓ : Γ ≠ 0) (hc : ContinuousAt δ Er)
    (h0 : cos (δ Er) = 0) (hd : HasDerivAt (fun E => cot (δ E)) (-(2 / Γ)) Er) :
    Tendsto (fun E => (sin (δ E) ^ 2 / ((Γ / 2) ^ 2 / ((E - Er) ^ 2 + (Γ / 2) ^ 2)) - 1)
      / (E - Er) ^ 2) (𝓝[≠] Er) (𝓝 0) := by
  have hs0 : sin (δ Er) ≠ 0 := fun h => by
    have := sin_sq_add_cos_sq (δ Er)
    rw [h, h0] at this
    norm_num at this
  have hs : ∀ᶠ E in 𝓝[≠] Er, sin (δ E) ≠ 0 :=
    nhdsWithin_le_nhds ((continuous_sin.continuousAt.comp hc).eventually_ne hs0)
  have hc0 : cot (δ Er) = 0 := by rw [cot_eq_cos_div_sin, h0, zero_div]
  have hq : Tendsto (fun E => cot (δ E) / (E - Er)) (𝓝[≠] Er) (𝓝 (-(2 / Γ))) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun E => ?_
    rw [slope_def_field, hc0, sub_zero]
  have hcot : Tendsto (fun E => cot (δ E)) (𝓝[≠] Er) (𝓝 0) := by
    have := hd.continuousAt.tendsto
    rw [hc0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hlim := ((tendsto_const_nhds (x := (2 / Γ) ^ 2)).sub (hq.pow 2)).div
    ((hcot.pow 2).const_add 1) (by norm_num)
  have e0 : ((2 / Γ) ^ 2 - (-(2 / Γ)) ^ 2) / (1 + 0 ^ 2) = 0 := by
    rw [neg_sq, sub_self, zero_div]
  rw [e0] at hlim
  refine hlim.congr' ?_
  filter_upwards [hs, self_mem_nhdsWithin] with E hE (hne : E ≠ Er)
  have hx : E - Er ≠ 0 := sub_ne_zero.2 hne
  have hpos : (0 : ℝ) < 1 + cot (δ E) ^ 2 := by positivity
  have hpos' : 0 < (E - Er) ^ 2 + (Γ / 2) ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_two_pos_of_ne_zero (div_ne_zero hΓ two_ne_zero))
  rw [Pi.div_apply, sin_sq_eq_inv hE]
  have := hpos.ne'
  have := hpos'.ne'
  field_simp
  ring

/-- **At a resonance** `dδ/dE = 2/Γ`: the phase rises through `π/2`, and the time delay is
`4ħ/Γ`. -/
theorem resonance_deriv_phase {δ : ℝ → ℝ} {Er Γ d : ℝ} (hδ : HasDerivAt δ d Er)
    (h0 : cos (δ Er) = 0) (hd : HasDerivAt (fun E => cot (δ E)) (-(2 / Γ)) Er) : d = 2 / Γ := by
  have hs2 : sin (δ Er) ^ 2 = 1 := by rw [sin_sq, h0, zero_pow two_ne_zero, sub_zero]
  have hs0 : sin (δ Er) ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at hs2
    exact zero_ne_one hs2
  have h1 : HasDerivAt (fun E => cos (δ E) / sin (δ E)) (-d) Er := by
    refine (hδ.cos.div hδ.sin hs0).congr_deriv ?_
    rw [h0, hs2]
    linear_combination -d * hs2
  have e : (fun E => cot (δ E)) = fun E => cos (δ E) / sin (δ E) :=
    funext fun E => cot_eq_cos_div_sin _
  rw [e] at hd
  exact neg_inj.1 (h1.unique hd)

end PhysicsMath.QuantumMechanics.PotentialScattering
