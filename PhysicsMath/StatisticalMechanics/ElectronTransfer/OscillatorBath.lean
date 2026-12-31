module

public import PhysicsMath.Mathematics.GaussianLinearForms
public import PhysicsMath.StatisticalMechanics.ElectronTransfer.TwoStates
public import PhysicsMath.StatisticalMechanics.HeatBaths.Noise

/-!
# Harmonic coordinates and a linear gap

The nuclei are finitely many harmonic oscillators, `H_R = ∑ (p²/2 + ω² q²/2)`, and the gap
between the two electronic states is linear, `X = ΔE - ∑ c q`. Then the gap is Gaussian with the
mean `ΔE` and the variance `T ∑ c²/ω²`, so that the reorganization energy is
`λ = ∑ c²/2ω²`, independent of the temperature, and the free energy of the reaction is
`ΔF = ΔE - λ`.

## Physical assumptions
The equations describe a system; they are not postulates of this file.
- **Classical** harmonic oscillators in thermal equilibrium (`k_B = 1`), the oscillator bath of
  `HeatBaths/Basic.lean`.
- The second electronic state differs by a constant and a term linear in the coordinates: the
  frequencies are the same, the equilibrium positions are shifted.

## Main definitions
- `bathGap`

## Main results
- `canonicalLaw_bathEnergy`, `map_bathGap`: **the gap is Gaussian**
- `reorganizationEnergy_bath`: **`λ = ∑ c²/2ω²`**
- `bath_gaussian_gap`: `ΔF = ΔE - λ`, and in the second state the mean of the gap is `ΔF - λ`

## Not covered
Quantum vibrations of the nuclei.

## References
- R. A. Marcus, N. Sutin, *Electron transfers in chemistry and biology*, Biochim. Biophys. Acta
  **811**, 265 (1985), doi 10.1016/0304-4173(85)90014-X
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.GrandCanonical
open PhysicsMath.StatisticalMechanics.HeatBaths
open scoped NNReal ENNReal

namespace PhysicsMath.StatisticalMechanics.ElectronTransfer

variable {ι : Type*} [Fintype ι] (B : OscillatorBath ι) {T : ℝ}

/-- **The gap** `ΔE - ∑ c_j q_j` between the two electronic states. -/
noncomputable def bathGap (ΔE : ℝ) (z : (ι → ℝ) × (ι → ℝ)) : ℝ :=
  ΔE - ∑ j, B.coupling j * z.1 j

/-- The canonical distribution of the oscillators in the first state is the one of
`HeatBaths/Noise.lean`. -/
theorem canonicalLaw_bathEnergy (T x : ℝ) :
    canonicalLaw volume T (bathEnergy B x) = bathCanonical B T x := by
  have e : ∀ z : (ι → ℝ) × (ι → ℝ), -bathEnergy B x z / T = -T⁻¹ * bathEnergy B x z := fun z => by
    ring
  simp only [canonicalLaw, bathCanonical, Measure.tilted, gibbsDensity, statePartitionFunction, e]

private theorem integrable_exp_bathEnergy (hT : 0 < T) (x : ℝ) :
    Integrable (fun z => exp (-bathEnergy B x z / T)) := by
  by_contra h
  have h0 : bathCanonical B T x = 0 := by
    rw [← canonicalLaw_bathEnergy, canonicalLaw, tilted_of_not_integrable h]
  have h1 := map_bathCanonical B hT x
  rw [h0, Measure.map_zero] at h1
  have : IsProbabilityMeasure (thermalLaw B T) := inferInstance
  exact this.ne_zero _ h1.symm

/-- The energy of the second state is that of shifted oscillators, up to a constant. -/
private theorem bathEnergy_add_bathGap (ΔE : ℝ) (z : (ι → ℝ) × (ι → ℝ)) :
    bathEnergy B 0 z + bathGap B ΔE z
      = bathEnergy B 1 z + (ΔE - ∑ j, B.coupling j ^ 2 / (2 * B.freq j ^ 2)) := by
  have h : ∑ j, (z.2 j ^ 2 / 2 + B.freq j ^ 2 * displacement B j (z.1 j) 0 ^ 2 / 2)
      = ∑ j, ((z.2 j ^ 2 / 2 + B.freq j ^ 2 * displacement B j (z.1 j) 1 ^ 2 / 2)
        + B.coupling j * z.1 j - B.coupling j ^ 2 / (2 * B.freq j ^ 2)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have := (B.freq_pos j).ne'
    simp only [displacement]
    field_simp
    ring
  rw [bathEnergy, bathEnergy, bathGap, h, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

private theorem integrable_exp_bathEnergy_add_gap (hT : 0 < T) (ΔE : ℝ) :
    Integrable (fun z => exp (-(bathEnergy B 0 z + bathGap B ΔE z) / T)) := by
  refine ((integrable_exp_bathEnergy B hT 1).const_mul
    (exp (-(ΔE - ∑ j, B.coupling j ^ 2 / (2 * B.freq j ^ 2)) / T))).congr (ae_of_all _ fun z => ?_)
  simp only [bathEnergy_add_bathGap, ← exp_add]
  congr 1
  ring

/-- **The gap of harmonic coordinates is Gaussian**, with the mean `ΔE` and the variance
`T ∑ c²/ω²`. -/
theorem map_bathGap (hT : 0 < T) (ΔE : ℝ) :
    (canonicalLaw volume T (bathEnergy B 0)).map (bathGap B ΔE)
      = gaussianReal ΔE (∑ j, B.coupling j ^ 2 * (T / B.freq j ^ 2)).toNNReal := by
  set a : ι ⊕ ι → ℝ := Sum.elim (fun j => -B.coupling j) fun _ => 0 with ha
  have hlaw : HasLaw (fun w : ι ⊕ ι → ℝ => w) (thermalLaw B T) (thermalLaw B T) := HasLaw.id
  have h := (hasLaw_sum_mul_of_pi_gaussian hlaw a).map_eq
  have hV : ∑ k, a k ^ 2 * (thermalVariance B T k : ℝ)
      = ∑ j, B.coupling j ^ 2 * (T / B.freq j ^ 2) := by
    rw [Fintype.sum_sum_type]
    simp only [ha, Sum.elim_inl, Sum.elim_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul, Finset.sum_const_zero, add_zero, neg_sq, thermalVariance]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Real.coe_toNNReal _ (div_pos hT (pow_pos (B.freq_pos j) 2)).le]
  rw [hV, ← map_bathCanonical B hT 0] at h
  have hs : Measurable fun z : (ι → ℝ) × (ι → ℝ) =>
      Sum.elim (fun j => displacement B j (z.1 j) 0) z.2 := by
    refine Measurable.of_eval fun k => ?_
    rcases k with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr, displacement] <;> fun_prop
  rw [Measure.map_map (by fun_prop) hs] at h
  have e : bathGap B ΔE = (fun y => ΔE + y) ∘ ((fun w => ∑ k, a k * w k) ∘
      fun z => Sum.elim (fun j => displacement B j (z.1 j) 0) z.2) := by
    funext z
    simp only [Function.comp_apply, bathGap, Fintype.sum_sum_type, ha, Sum.elim_inl,
      Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, displacement, mul_zero, zero_div,
      sub_zero, neg_mul, Finset.sum_neg_distrib]
    ring
  rw [canonicalLaw_bathEnergy, e, ← Measure.map_map (by fun_prop) (by fun_prop), h,
    gaussianReal_map_const_add, zero_add]

/-- **The reorganization energy of a bath of oscillators** is `∑ c²/2ω²`. -/
theorem reorganizationEnergy_bath (hT : 0 < T) :
    reorganizationEnergy (∑ j, B.coupling j ^ 2 * (T / B.freq j ^ 2)).toNNReal T
      = ∑ j, B.coupling j ^ 2 / (2 * B.freq j ^ 2) := by
  rw [reorganizationEnergy, Real.coe_toNNReal _ (Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) (div_pos hT (pow_pos (B.freq_pos j) 2)).le), Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := hT.ne'
  have := (B.freq_pos j).ne'
  field_simp

/-- **A bath of oscillators obeys Marcus's theory**: the free energy of the reaction is
`ΔF = ΔE - λ`, and in the second state the gap is Gaussian with the mean `ΔF - λ`. -/
theorem bath_gaussian_gap (hT : 0 < T) (ΔE : ℝ) {ΔF lam : ℝ}
    (hlam : lam = ∑ j, B.coupling j ^ 2 / (2 * B.freq j ^ 2))
    (hΔ : ΔF = configFreeEnergy volume T (bathEnergy B 0 + bathGap B ΔE)
      - configFreeEnergy volume T (bathEnergy B 0)) :
    ΔF = ΔE - lam
      ∧ (canonicalLaw volume T (bathEnergy B 0 + bathGap B ΔE)).map (bathGap B ΔE)
        = gaussianReal (ΔF - lam) (∑ j, B.coupling j ^ 2 * (T / B.freq j ^ 2)).toNNReal := by
  have hm : Measurable (bathGap B ΔE) := by
    unfold bathGap
    fun_prop
  have h := gaussian_gap (μ := volume) (H := bathEnergy B 0) (X := bathGap B ΔE) hT.ne' hm
    (integrable_exp_bathEnergy B hT 0) (integrable_exp_bathEnergy_add_gap B hT ΔE)
    (map_bathGap B hT ΔE) hΔ
  rw [reorganizationEnergy_bath B hT, ← hlam] at h
  exact ⟨by rw [h.1, add_sub_cancel_right], h.2⟩

end PhysicsMath.StatisticalMechanics.ElectronTransfer
