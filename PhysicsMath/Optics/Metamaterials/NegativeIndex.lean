module

public import PhysicsMath.Optics.Metamaterials.SplitRings
public import PhysicsMath.Optics.NegativeRefraction.Basic
public import PhysicsMath.Optics.SurfaceWaves.Plasmon

/-!
# Both constants negative: rings and thin wires

Rings with a slit give `μ < 0` for `ω₀ < ω < ω₀/√(1-F)`; thin wires give the permittivity
`ε = 1 - ω_p²/ω²` of free charges, negative below `ω_p`. With only one of the two negative, no
wave with a real wave vector runs through the material. With both together, for
`ω_p ≥ ω₀/√(1-F)`, waves run again in the band of the rings, and their energy flows against the
wave vector.

## Physical assumptions
- The macroscopic Maxwell equations with `D = εE`, `B = μH` at one frequency, as in
  `Optics/NegativeRefraction/` (`MaxwellSigned`).
- **The effective medium** is an input that describes it: rings as in `SplitRings.lean` without
  losses give `μ`, and wires give `ε = 1 - ω_p²/ω²` (`plasmaPermittivity`), the response of free
  charges. That the two do not disturb each other is assumed.

Not covered: losses, the derivation of the plasma frequency of wires, the interaction of rings
and wires, waves with a particular polarization relative to them.

## Main results
- `band_constants_neg`: both constants are negative in the band
- `exists_wave_in_band`, `sum_meanFlux_mul_neg`: waves run, with the energy against `k`
- `no_wave_rings_only`, `no_wave_wires_only`

## References
- J. B. Pendry, A. J. Holden, W. J. Stewart, I. Youngs, *Extremely low frequency plasmons in
  metallic mesostructures*, Phys. Rev. Lett. **76**, 4773 (1996)
- D. R. Smith, W. J. Padilla, D. C. Vier, S. C. Nemat-Nasser, S. Schultz, *Composite medium with
  simultaneously negative permeability and permittivity*, Phys. Rev. Lett. **84**, 4184 (2000)
- R. A. Shelby, D. R. Smith, S. Schultz, *Experimental verification of a negative index of
  refraction*, Science **292**, 77 (2001)
-/

@[expose] public section

open Complex PhysicsMath.Optics.Interfaces PhysicsMath.Optics.NegativeRefraction
open PhysicsMath.Optics.SurfaceWaves PhysicsMath.SpaceTime.Minkowski
open scoped Matrix

namespace PhysicsMath.Optics.Metamaterials

variable {F ω₀ ωp ω : ℝ}

private theorem plasmaPermittivity_neg (hω : 0 < ω) (h : ω < ωp) :
    plasmaPermittivity ωp ω < 0 := by
  have h2 : ω ^ 2 < ωp ^ 2 := pow_lt_pow_left₀ h hω.le two_ne_zero
  rw [plasmaPermittivity, sub_neg, one_lt_div (pow_pos hω 2)]
  exact h2

/-- **Both constants are negative** for `ω₀ < ω < ω₀/√(1-F)` if `ω_p ≥ ω₀/√(1-F)`. -/
theorem band_constants_neg (hF : 0 < F) (hF1 : F < 1) (h0 : 0 < ω₀)
    (hp : ω₀ / √(1 - F) ≤ ωp) (h1 : ω₀ < ω) (h2 : ω < ω₀ / √(1 - F)) :
    plasmaPermittivity ωp ω < 0 ∧ losslessPermeability F ω₀ ω < 0 :=
  ⟨plasmaPermittivity_neg (h0.trans h1) (h2.trans_le hp),
    (losslessPermeability_neg_iff hF hF1 h0 (h0.trans h1)).2 ⟨h1, h2⟩⟩

/-- **Waves run in the band**: there is a plane wave with a real wave vector that solves Maxwell's
equations with the constants of rings and wires together. -/
theorem exists_wave_in_band (hF : 0 < F) (hF1 : F < 1) (h0 : 0 < ω₀)
    (hp : ω₀ / √(1 - F) ≤ ωp) (h1 : ω₀ < ω) (h2 : ω < ω₀ / √(1 - F)) :
    ∃ (k : Fin 3 → ℝ) (e b : Fin 3 → ℂ), e ≠ 0 ∧ ∀ x : FourVector,
      MaxwellSigned (plasmaPermittivity ωp ω) (losslessPermeability F ω₀ ω)
        (planeWave (fun i => k i) ω e) (planeWave (fun i => k i) ω b) x := by
  obtain ⟨hε, hμ⟩ := band_constants_neg hF hF1 h0 hp h1 h2
  obtain ⟨k, e, b, he, h⟩ :=
    (exists_real_wave_iff hε.ne hμ.ne (h0.trans h1).ne').2 (mul_pos_of_neg_of_neg hε hμ)
  exact ⟨k, e, b, he, fun x => (maxwellSigned_planeWave_iff hε.ne hμ.ne _ _ _ _ x).2 h⟩

/-- **The energy flows against the wave vector**: for every wave of the band with a real wave
vector, `S·k < 0`. -/
theorem sum_meanFlux_mul_neg (hF : 0 < F) (hF1 : F < 1) (h0 : 0 < ω₀)
    (hp : ω₀ / √(1 - F) ≤ ωp) (h1 : ω₀ < ω) (h2 : ω < ω₀ / √(1 - F))
    {k : Fin 3 → ℝ} {e b : Fin 3 → ℂ} (he : e ≠ 0) (x : FourVector)
    (h : MaxwellSigned (plasmaPermittivity ωp ω) (losslessPermeability F ω₀ ω)
      (planeWave (fun i => k i) ω e) (planeWave (fun i => k i) ω b) x) :
    ∑ i, meanFlux (losslessPermeability F ω₀ ω) e b i * k i < 0 := by
  obtain ⟨hε, hμ⟩ := band_constants_neg hF hF1 h0 hp h1 h2
  have hω : 0 < ω := h0.trans h1
  have hw := (maxwellSigned_planeWave_iff hε.ne hμ.ne _ _ _ _ x).1 h
  have hk : k ≠ 0 := by
    rintro rfl
    have hd := hw.dispersion he
    have hz : ((plasmaPermittivity ωp ω : ℂ) * losslessPermeability F ω₀ ω * ω ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hε.ne) (ofReal_ne_zero.2 hμ.ne))
        (pow_ne_zero 2 (ofReal_ne_zero.2 hω.ne'))
    exact hz (hd ▸ by simp [dotProduct])
  obtain ⟨i, hi⟩ := Function.ne_iff.1 he
  have hE : 0 < ∑ i, normSq (e i) :=
    Finset.sum_pos' (fun _ _ => normSq_nonneg _) ⟨i, Finset.mem_univ i, normSq_pos.2 hi⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hk
  have hK : 0 < ∑ i, k i * k i :=
    Finset.sum_pos' (fun _ _ => mul_self_nonneg _)
      ⟨j, Finset.mem_univ j, mul_self_pos.2 hj⟩
  rw [meanFlux_eq_smul hw hω.ne']
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  exact mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg hE
    (mul_neg_of_pos_of_neg two_pos (mul_neg_of_neg_of_pos hμ hω))) hK

/-- **Rings alone**: in their band of negative `μ` no wave with a real wave vector runs. -/
theorem no_wave_rings_only (hF : 0 < F) (hF1 : F < 1) (h0 : 0 < ω₀) (h1 : ω₀ < ω)
    (h2 : ω < ω₀ / √(1 - F)) :
    ¬∃ (k : Fin 3 → ℝ) (e b : Fin 3 → ℂ), e ≠ 0 ∧
      IsSignedWave 1 (losslessPermeability F ω₀ ω) (fun i => k i) ω e b := by
  have hμ := (losslessPermeability_neg_iff hF hF1 h0 (h0.trans h1)).2 ⟨h1, h2⟩
  rw [exists_real_wave_iff one_ne_zero hμ.ne (h0.trans h1).ne', one_mul]
  exact hμ.asymm

/-- **Wires alone**: below the plasma frequency no wave with a real wave vector runs. -/
theorem no_wave_wires_only (hω : 0 < ω) (h : ω < ωp) :
    ¬∃ (k : Fin 3 → ℝ) (e b : Fin 3 → ℂ), e ≠ 0 ∧
      IsSignedWave (plasmaPermittivity ωp ω) 1 (fun i => k i) ω e b := by
  have hε := plasmaPermittivity_neg hω h
  rw [exists_real_wave_iff hε.ne one_ne_zero hω.ne', mul_one]
  exact hε.asymm

end PhysicsMath.Optics.Metamaterials
