module

public import PhysicsMath.CondensedMatter.Ferroelectrics.IonicCrystal
public import PhysicsMath.Optics.SurfaceWaves.Polariton

/-!
# The surface wave of an ionic crystal

An ionic crystal against the vacuum carries a bound wave where `ε(ω) < -1`, that is for
`ω_T < ω < ω_s`, with `β² = ω² ε/(1 + ε)`. The wave number diverges at `ω_s`, where `ε = -1`:
this is the frequency of the surface wave at short waves, `ω_s² = ω_T² (ε_s + 1)/(ε_∞ + 1)`,
between `ω_T` and `ω_L`.

## Physical assumptions
- The permittivity of Huang's equations without damping (`IonicCrystal`), an input that describes
  the crystal.
- `MaxwellEps` and the conditions at the surface of `Polariton.lean`.

## Main definitions
- `surfaceFrequency`

## Main results
- `permittivity_eq_neg_one_iff`, `surfaceFrequency_sq`, `surfaceFrequency_mem_Ioo`
- `exists_surfaceWave`, `tendsto_surfaceWave_wavenumber`

## References
- R. H. Lyddane, R. G. Sachs, E. Teller, *On the Polar Vibrations of Alkali Halides*,
  Phys. Rev. **59**, 673 (1941), doi 10.1103/PhysRev.59.673
-/

@[expose] public section

open Real Set Filter PhysicsMath.CondensedMatter.Ferroelectrics
open scoped Topology

namespace PhysicsMath.Optics.SurfaceWaves

variable (C : IonicCrystal) {ω : ℝ}

/-- The frequency `ω_s = √(ω_T² + g²/(ε_∞ + 1))` of the surface wave at short waves. -/
noncomputable def surfaceFrequency : ℝ := √(C.ωT ^ 2 + C.g ^ 2 / (C.εInf + 1))

private theorem add_one_pos : 0 < C.εInf + 1 := add_pos C.εInf_pos one_pos

private theorem coupling_div_pos : 0 < C.g ^ 2 / (C.εInf + 1) :=
  div_pos C.sq_coupling_pos (add_one_pos C)

theorem surfaceFrequency_sq_eq :
    surfaceFrequency C ^ 2 = C.ωT ^ 2 + C.g ^ 2 / (C.εInf + 1) :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (coupling_div_pos C).le)

/-- `ω_s² = ω_T² (ε_s + 1)/(ε_∞ + 1)`. -/
theorem surfaceFrequency_sq :
    surfaceFrequency C ^ 2
      = C.ωT ^ 2 * (C.staticPermittivity + 1) / (C.εInf + 1) := by
  have h := (pow_pos C.ωT_pos 2).ne'
  have h1 := (add_one_pos C).ne'
  have h2 : C.g ^ 2 / C.ωT ^ 2 * C.ωT ^ 2 = C.g ^ 2 := div_mul_cancel₀ _ h
  rw [surfaceFrequency_sq_eq, C.staticPermittivity_eq, eq_div_iff h1, add_mul,
    div_mul_cancel₀ _ h1]
  linear_combination -h2

/-- `ω_s` lies between `ω_T` and `ω_L`. -/
theorem surfaceFrequency_mem_Ioo :
    surfaceFrequency C ∈ Ioo C.ωT C.longitudinalFrequency := by
  have hs : 0 ≤ surfaceFrequency C := sqrt_nonneg _
  constructor
  · refine lt_of_pow_lt_pow_left₀ 2 hs ?_
    rw [surfaceFrequency_sq_eq]
    exact lt_add_of_pos_right _ (coupling_div_pos C)
  · refine lt_of_pow_lt_pow_left₀ 2 C.longitudinalFrequency_pos.le ?_
    rw [surfaceFrequency_sq_eq, C.longitudinalFrequency_sq]
    exact add_lt_add_right (div_lt_div_of_pos_left C.sq_coupling_pos C.εInf_pos
      (lt_add_one _)) _

/-- **`ε = -1`** exactly at the surface frequency. -/
theorem permittivity_eq_neg_one_iff (hω : ω ^ 2 ≠ C.ωT ^ 2) :
    C.permittivity ω = -1 ↔ ω ^ 2 = surfaceFrequency C ^ 2 := by
  have hd : C.ωT ^ 2 - ω ^ 2 ≠ 0 := sub_ne_zero.mpr hω.symm
  have h1 := (add_one_pos C).ne'
  have e : C.permittivity ω + 1
      = (C.εInf + 1) / (C.ωT ^ 2 - ω ^ 2) * (surfaceFrequency C ^ 2 - ω ^ 2) := by
    rw [IonicCrystal.permittivity, surfaceFrequency_sq_eq]
    field_simp
    ring
  rw [← add_eq_zero_iff_eq_neg, e, mul_eq_zero, or_iff_right (div_ne_zero h1 hd), sub_eq_zero,
    eq_comm]

private theorem permittivity_lt_neg_one (h : ω ∈ Ioo C.ωT (surfaceFrequency C)) :
    C.permittivity ω < -1 := by
  have hω : 0 < ω := C.ωT_pos.trans h.1
  have h1 : C.ωT ^ 2 < ω ^ 2 := pow_lt_pow_left₀ h.1 C.ωT_pos.le two_ne_zero
  have h2 : ω ^ 2 < surfaceFrequency C ^ 2 := pow_lt_pow_left₀ h.2 hω.le two_ne_zero
  have hd : C.ωT ^ 2 - ω ^ 2 < 0 := sub_neg.mpr h1
  have ha := add_one_pos C
  have e : C.permittivity ω + 1
      = (C.εInf + 1) / (C.ωT ^ 2 - ω ^ 2) * (surfaceFrequency C ^ 2 - ω ^ 2) := by
    rw [IonicCrystal.permittivity, surfaceFrequency_sq_eq]
    have := hd.ne
    field_simp
    ring
  have h3 := mul_neg_of_neg_of_pos (div_neg_of_pos_of_neg ha hd) (sub_pos.mpr h2)
  linarith

/-- **The surface wave of the crystal**: for `ω_T < ω < ω_s` there is a wave bound to the surface,
with `β² = ω² ε/(1 + ε)`. -/
theorem exists_surfaceWave (h : ω ∈ Ioo C.ωT (surfaceFrequency C)) :
    ∃ β, β ^ 2 = ω ^ 2 * C.permittivity ω / (1 + C.permittivity ω) ∧
      ∃ a₁ b₁ a₂ b₂, IsBoundWave 1 (C.permittivity ω) ω β a₁ b₁ a₂ b₂ ∧
        IsBoundWave.IsTM b₁ b₂ ∧
        ((∃ z ≤ 0, b₁ z 1 ≠ 0) ∨ ∃ z, 0 ≤ z ∧ b₂ z 1 ≠ 0) := by
  have hε := permittivity_lt_neg_one C h
  have hω : 0 < ω := C.ωT_pos.trans h.1
  have hq : 0 ≤ ω ^ 2 * C.permittivity ω / (1 + C.permittivity ω) :=
    div_nonneg_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
      (by linarith)
  refine ⟨√(ω ^ 2 * C.permittivity ω / (1 + C.permittivity ω)), Real.sq_sqrt hq, ?_⟩
  refine (exists_isBoundWave_tm_iff one_ne_zero (by linarith) hω.ne').mpr
    ⟨by linarith, by linarith, ?_⟩
  rw [Real.sq_sqrt hq, one_mul]

/-- **Short waves**: the wave number of the surface wave diverges as `ω → ω_s`. -/
theorem tendsto_surfaceWave_wavenumber :
    Tendsto (fun ω => ω ^ 2 * C.permittivity ω / (1 + C.permittivity ω))
      (𝓝[<] surfaceFrequency C) atTop := by
  have hs := surfaceFrequency_mem_Ioo C
  have hs0 : 0 < surfaceFrequency C := C.ωT_pos.trans hs.1
  have hT : surfaceFrequency C ^ 2 ≠ C.ωT ^ 2 :=
    (pow_lt_pow_left₀ hs.1 C.ωT_pos.le two_ne_zero).ne'
  have hm : C.permittivity (surfaceFrequency C) = -1 := (permittivity_eq_neg_one_iff C hT).mpr rfl
  have hc : ContinuousAt C.permittivity (surfaceFrequency C) := by
    unfold IonicCrystal.permittivity
    exact continuousAt_const.add (continuousAt_const.div
      (continuousAt_const.sub (continuousAt_id.pow 2)) (sub_ne_zero.mpr hT.symm))
  have hev : ∀ᶠ ω in 𝓝[<] surfaceFrequency C, ω ∈ Ioo C.ωT (surfaceFrequency C) :=
    Ioo_mem_nhdsLT hs.1
  have hnum : Tendsto (fun ω => ω ^ 2 * C.permittivity ω) (𝓝[<] surfaceFrequency C)
      (𝓝 (surfaceFrequency C ^ 2 * -1)) :=
    hm ▸ ((continuousAt_id.pow 2).mul hc).tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ω => 1 + C.permittivity ω) (𝓝[<] surfaceFrequency C) (𝓝[<] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hev.mono fun ω h => ?_⟩
    · have h := (hc.tendsto.const_add 1).mono_left
        (nhdsWithin_le_nhds (s := Iio (surfaceFrequency C)))
      rwa [hm, add_neg_cancel] at h
    · have := permittivity_lt_neg_one C h
      exact mem_Iio.mpr (by linarith)
  have hinv := tendsto_inv_nhdsLT_zero.comp hden
  refine (hnum.neg_mul_atBot ?_ hinv).congr fun ω => ?_
  · exact mul_neg_of_pos_of_neg (pow_pos hs0 2) (by norm_num)
  · rw [Function.comp_apply, div_eq_mul_inv]

end PhysicsMath.Optics.SurfaceWaves
