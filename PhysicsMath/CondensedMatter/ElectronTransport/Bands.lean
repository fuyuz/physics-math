module

public import PhysicsMath.CondensedMatter.ElectronTransport.Boltzmann
public import PhysicsMath.Mathematics.PeriodicBox

/-!
# Full bands do not conduct, and holes

The velocity of the band `ε(k)` is `v = ∇ε/ħ`. For a band that is periodic in `k` the mean of `v`
over a period vanishes. So a band in which all states are occupied, `f = 1`, carries no current in
any field, and the current of the electrons of a band is that of carriers of the opposite charge in
the empty states, `1 - f`.

## Physical assumptions
Those of `Boltzmann.lean`; a band `ε` with the period `Gᵢ` in the `i`-th coordinate of `k` (a
rectangular lattice, or coordinates adapted to the lattice), and the velocity `∇ε/ħ`.

## Main definitions
- `bandVelocity ħ ε`, `cellMeasure G`

## Main results
- `integral_bandVelocity_eq_zero`
- `full_band_does_not_conduct`: in any field the only bounded stationary solution with `f₀ = 1`
  is `f = 1`, and it carries no current
- `currentDensity_eq_holes`

## References
- F. Bloch, *Über die Quantenmechanik der Elektronen in Kristallgittern*, Z. Phys. **52**, 555
  (1929)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.ElectronTransport

variable {d : ℕ} {G : Fin d → ℝ} {e ħ τ : ℝ} {ε f : (Fin d → ℝ) → ℝ}

/-- The velocity `vᵢ = ∂ᵢε/ħ` of the states of the band `ε`. -/
noncomputable def bandVelocity (ħ : ℝ) (ε : (Fin d → ℝ) → ℝ) (k : Fin d → ℝ) : Fin d → ℝ :=
  fun i => fderiv ℝ ε k (Pi.single i 1) / ħ

/-- The measure `dᵈk/(2π)ᵈ` on one period of the wave vectors. -/
noncomputable def cellMeasure (G : Fin d → ℝ) : Measure (Fin d → ℝ) :=
  (stateMeasure (Fin d → ℝ) d).restrict (periodBox G)

theorem integral_cellMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : (Fin d → ℝ) → E) :
    ∫ k, g k ∂cellMeasure G = ((2 * π) ^ d)⁻¹ • ∫ k in periodBox G, g k := by
  rw [cellMeasure, stateMeasure, Measure.restrict_smul, integral_smul_measure,
    ENNReal.toReal_ofReal (by positivity)]

theorem continuous_bandVelocity (hε : ContDiff ℝ 1 ε) : Continuous (bandVelocity ħ ε) :=
  continuous_pi fun _ =>
    ((hε.continuous_fderiv one_ne_zero).clm_apply continuous_const).div_const ħ

theorem integrable_cellMeasure {E : Type*} [NormedAddCommGroup E] {g : (Fin d → ℝ) → E}
    (hg : Continuous g) : Integrable g (cellMeasure G) := by
  rw [cellMeasure, stateMeasure, Measure.restrict_smul]
  exact (integrableOn_periodBox hg).smul_measure ENNReal.ofReal_ne_top

/-- **The mean velocity of a band vanishes.** -/
theorem integral_bandVelocity_eq_zero (hG : ∀ i, 0 < G i) (hε : ContDiff ℝ 1 ε)
    (hp : IsBoxPeriodic G ε) (ħ : ℝ) : ∫ k, bandVelocity ħ ε k ∂cellMeasure G = 0 := by
  funext i
  have h := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).integral_comp_comm
    (integrable_cellMeasure (G := G) (continuous_bandVelocity (ħ := ħ) hε))
  simp only [ContinuousLinearMap.proj_apply] at h
  rw [← h, integral_cellMeasure]
  simp only [bandVelocity, integral_div, setIntegral_periodBox_fderiv hG hε hp, zero_div,
    smul_zero, Pi.zero_apply]

/-- **A full band does not conduct**: with `f₀ = 1` the only bounded stationary solution of the
Boltzmann equation, for the flow of any fields, is `f = 1`, and its current vanishes. -/
theorem full_band_does_not_conduct (hτ : 0 < τ) (hG : ∀ i, 0 < G i) (hε : ContDiff ℝ 1 ε)
    (hp : IsBoxPeriodic G ε) {Φ : Flow ℝ (Fin d → ℝ)}
    (hf : SolvesBoltzmann τ Φ (fun _ => 1) f) {N : ℝ} (hN : ∀ k, |f k| ≤ N) :
    f = (fun _ => 1) ∧ currentDensity (-e) (cellMeasure G) (bandVelocity ħ ε) f = 0 := by
  have h : f = fun _ => 1 := by
    rw [hf.eq_chambers hτ continuous_const (M := 1) (fun _ => abs_one.le) hN]
    exact funext fun k => chambers_const hτ 1 k
  refine ⟨h, ?_⟩
  simp only [h, currentDensity, one_smul, integral_bandVelocity_eq_zero hG hε hp, smul_zero]

/-- **Holes**: the current of the electrons of charge `-e` in the states `f` of a band equals that
of carriers of charge `+e` in the empty states `1 - f`. -/
theorem currentDensity_eq_holes (hG : ∀ i, 0 < G i) (hε : ContDiff ℝ 1 ε)
    (hp : IsBoxPeriodic G ε)
    (hf : Integrable (fun k => f k • bandVelocity ħ ε k) (cellMeasure G)) :
    currentDensity (-e) (cellMeasure G) (bandVelocity ħ ε) f
      = currentDensity e (cellMeasure G) (bandVelocity ħ ε) (fun k => 1 - f k) := by
  simp only [currentDensity, sub_smul, one_smul]
  rw [integral_sub (integrable_cellMeasure (continuous_bandVelocity hε)) hf,
    integral_bandVelocity_eq_zero hG hε hp, zero_sub, smul_neg, ← neg_smul, mul_neg]

end PhysicsMath.CondensedMatter.ElectronTransport
