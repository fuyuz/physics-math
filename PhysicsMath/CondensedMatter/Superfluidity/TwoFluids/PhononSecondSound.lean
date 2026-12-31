module

public import PhysicsMath.CondensedMatter.Superfluidity.TwoFluids.Sounds
public import PhysicsMath.CondensedMatter.Superfluidity.TwoFluids.NormalDensity

/-!
# Second sound of a gas of phonons

At low temperatures the excitations of helium are phonons. With their normal density
`ρ_n = 4E/(3c²)`, the entropy per mass `σ = s/ρ` and the heat capacity per mass `3s/ρ`, the
speed of second sound is `u₂² = (ρ_s/ρ) c²/3`. As `T → 0` it tends to `c/√3` (Landau): second
sound is then a sound wave in the gas of phonons.

## Physical assumptions (inputs and approximations)
- The excitations are phonons `ε = c|p|` (`NormalDensity.lean`), and `ρ_s = ρ - ρ_n` with a
  constant total density `ρ`.
- The linear two-fluid equations (`Hydrodynamics.lean`), with the thermal expansion neglected
  (`α = 0`), so that the two heat capacities are equal to the one of the phonons.
No new postulate.

## Main definitions
- `phononSecondSoundSq ħ c ρ T`

## Main results
- `phononSecondSoundSq_eq`: `u₂² = (ρ_s/ρ) c²/3`
- `tendsto_sqrt_phononSecondSoundSq`: `u₂ → c/√3`
- `phononSecondSound_wave`: the wave solves the two-fluid equations

## References
- L. Landau, *Theory of the Superfluidity of Helium II*, Phys. Rev. **60**, 356 (1941),
  doi 10.1103/PhysRev.60.356
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.Superfluidity

variable {ħ c ρ T : ℝ}

/-- The square of the speed of second sound `(ρ_s/ρ_n) σ² T/c_V` of a fluid of the density `ρ`
whose excitations are phonons, with `ρ_n` their normal density, `ρ_s = ρ - ρ_n`, `σ` their
entropy per mass and `c_V = (∂E/∂T)/ρ` their heat capacity per mass. -/
noncomputable def phononSecondSoundSq (ħ c ρ T : ℝ) : ℝ :=
  (ρ - normalDensity ħ T fun r => c * r) / (normalDensity ħ T fun r => c * r)
    * ((entropyDensity ħ T fun r => c * r) / ρ) ^ 2 * T
    / (deriv (fun T => energyDensity ħ T fun r => c * r) T / ρ)

/-- **Second sound of phonons**: `u₂² = (ρ_s/ρ) c²/3`. -/
theorem phononSecondSoundSq_eq (hħ : 0 < ħ) (hc : 0 < c) (hT : 0 < T) (hρ : ρ ≠ 0) :
    phononSecondSoundSq ħ c ρ T
      = (ρ - normalDensity ħ T fun r => c * r) / ρ * (c ^ 2 / 3) := by
  have hn : 0 < normalDensity ħ T fun r => c * r :=
    normalDensity_pos hħ hc hT (continuous_const_mul c) fun _ _ => le_rfl
  have hs : (entropyDensity ħ T fun r => c * r)
      = (normalDensity ħ T fun r => c * r) * c ^ 2 / T := by
    rw [← temperature_mul_entropyDensity_phonon hT hc, mul_div_cancel_left₀ _ hT.ne']
  rw [phononSecondSoundSq, (hasDerivAt_energyDensity_phonon hT hc ħ).deriv, hs]
  have := hn.ne'
  field_simp

/-- The normal density of phonons vanishes as `T → 0`. -/
theorem tendsto_normalDensity_phonon (hc : 0 < c) (ħ : ℝ) :
    Tendsto (fun T => normalDensity ħ T fun r => c * r) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun T : ℝ => 4 * (π ^ 2 * T ^ 4 / (30 * ħ ^ 3 * c ^ 3)) / (3 * c ^ 2))
      (𝓝 0) (𝓝 0) := by
    have hcont : Continuous fun T : ℝ =>
        4 * (π ^ 2 * T ^ 4 / (30 * ħ ^ 3 * c ^ 3)) / (3 * c ^ 2) := by fun_prop
    simpa using hcont.tendsto 0
  refine (h.mono_left nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun T hT => ?_)
  simp only [normalDensity_phonon hT hc, energyDensity_phonon hT hc]

/-- **Landau's limit** `u₂ → c/√3` as `T → 0`. -/
theorem tendsto_sqrt_phononSecondSoundSq (hħ : 0 < ħ) (hc : 0 < c) (hρ : ρ ≠ 0) :
    Tendsto (fun T => √(phononSecondSoundSq ħ c ρ T)) (𝓝[>] 0) (𝓝 (c / √3)) := by
  have h : Tendsto (fun T => (ρ - normalDensity ħ T fun r => c * r) / ρ * (c ^ 2 / 3))
      (𝓝[>] 0) (𝓝 ((ρ - 0) / ρ * (c ^ 2 / 3))) :=
    (((tendsto_normalDensity_phonon hc ħ).const_sub ρ).div_const ρ).mul_const _
  rw [sub_zero, div_self hρ, one_mul] at h
  have e : √(c ^ 2 / 3) = c / √3 := by
    rw [sqrt_div (sq_nonneg c), sqrt_sq hc.le]
  rw [← e]
  refine (h.congr' (eventually_nhdsWithin_of_forall fun T hT => ?_)).sqrt
  exact (phononSecondSoundSq_eq hħ hc hT hρ).symm

/-- The wave of second sound of the phonons solves the linear equations of the two fluids, with
the speed `u₂ = √(phononSecondSoundSq)`. -/
theorem phononSecondSound_wave (hħ : 0 < ħ) (hc : 0 < c) (hT : 0 < T) {ρp : ℝ}
    (hρs : (normalDensity ħ T fun r => c * r) < ρ) {n : Fin 3 → ℝ} (hn : ∑ i, n i ^ 2 = 1)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (Θ : ℝ) :
    let ρn := normalDensity ħ T fun r => c * r
    let σ := (entropyDensity ħ T fun r => c * r) / ρ
    let cv := deriv (fun T => energyDensity ħ T fun r => c * r) T / ρ
    let u := √(phononSecondSoundSq ħ c ρ T)
    IsTwoFluidPlaneWave (ρ - ρn) ρn σ ρp 0 cv T u n f 0 Θ (-(σ * Θ) / u)
      ((ρ - ρn) * σ * Θ / (ρn * u)) := by
  intro ρn σ cv u
  have hρn : 0 < ρn :=
    normalDensity_pos hħ hc hT (continuous_const_mul c) fun _ _ => le_rfl
  have hρ : 0 < ρ := hρn.trans hρs
  have hsq : 0 < phononSecondSoundSq ħ c ρ T := by
    rw [phononSecondSoundSq_eq hħ hc hT hρ.ne']
    exact mul_pos (div_pos (sub_pos.2 hρs) hρ) (by positivity)
  have hcv : cv ≠ 0 := by
    have h : cv = 3 * (ρn * c ^ 2 / T) / ρ := by
      simp only [cv, ρn]
      rw [(hasDerivAt_energyDensity_phonon hT hc ħ).deriv,
        ← temperature_mul_entropyDensity_phonon hT hc, mul_div_cancel_left₀ _ hT.ne']
    rw [h]
    have := hc.ne'
    have := hρn.ne'
    have := hT.ne'
    have := hρ.ne'
    positivity
  refine secondSound hρn.ne' (sqrt_pos.2 hsq).ne' ?_ hn hf Θ
  rw [show u ^ 2 = phononSecondSoundSq ħ c ρ T from sq_sqrt hsq.le]
  rw [phononSecondSoundSq]
  simp only [ρn, σ, cv] at hcv hρn ⊢
  have := hρn.ne'
  have := hT.ne'
  have := (div_ne_zero_iff.1 hcv).1
  field_simp

end PhysicsMath.CondensedMatter.Superfluidity
