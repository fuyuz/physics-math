module

public import PhysicsMath.CondensedMatter.FermiLiquids.EffectiveMass
public import PhysicsMath.CondensedMatter.FermiLiquids.ZeroSoundDipole

/-!
# The plasma frequency of a charged Fermi liquid

For charged particles with the interaction `g/r` the long range force adds `4πg/k²` to the
interaction of two excitations, that is `N₀ 4πg/k²` to `F₀`. As `k → 0` the zero sound of the
charged liquid becomes a plasma oscillation, `ω = s v_F k` with

`ω² → 4πg n/m`,

with the **bare** mass `m` of the particles, whatever `F₀` and `F₁` are: the effective mass in
`v_F = p_F/m*` and in `N₀` is cancelled by `1 + F₁/3 = m*/m`.

## Physical assumptions
- Those of `ZeroSoundDipole.lean` and of `EffectiveMass.lean` (Galilei invariance for the
  particles, here as the hypothesis `m*/m = 1 + F₁/3`).
- **The long range part** of the interaction is the Coulomb interaction of the charge densities in
  a uniform compensating background, treated self-consistently (Silin's extension of Landau's
  theory), an input: it replaces `F₀` by `F₀ + N₀ 4πg/k²`. In Heaviside–Lorentz units
  `g = e²/4π`, and `ω_p² = n e²/m` as in `PlasmaPhysics/ColdPlasma/`; in Gaussian units `g = e²`.

## Main results
- `eventually_exists_plasmon`: at long wavelengths the mode exists
- `tendsto_plasmon_frequency_sq`: **`ω² → 4πg n/m`**

## Not covered
The dispersion `ω(k) - ω_p`, damping by pairs of excitations, screening of `F₀`.

## References
- L. D. Landau, *Oscillations in a Fermi liquid*, Sov. Phys. JETP **5**, 101 (1957)
- V. P. Silin, *Theory of a degenerate electron liquid*, Sov. Phys. JETP **6**, 387 (1958)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

variable {F₀ F₁ N₀ g k : ℝ}

/-- `F₀` of a charged liquid at the wave number `k`: `F₀ + N₀ 4πg/k²`. -/
noncomputable def chargedMonopole (F₀ N₀ g k : ℝ) : ℝ := F₀ + N₀ * (4 * π * g / k ^ 2)

private theorem tendsto_chargedMonopole (hN : 0 < N₀) (hg : 0 < g) (F₀ : ℝ) :
    Tendsto (chargedMonopole F₀ N₀ g) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun k : ℝ => (k ^ 2)⁻¹) (𝓝[>] 0) atTop := by
    have h2 : Tendsto (fun k : ℝ => k ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
        exact pow_pos hk 2
    exact h2.inv_tendsto_nhdsGT_zero
  have hpos : 0 < N₀ * (4 * π * g) := by
    have := pi_pos
    positivity
  exact (tendsto_atTop_add_const_left _ F₀ (h.const_mul_atTop hpos)).congr fun k => by
    rw [chargedMonopole]
    ring

/-- **At long wavelengths the plasma mode exists**: the longitudinal relation of the charged
liquid has a root `s > 1`. -/
theorem eventually_exists_plasmon (hF : -3 < F₁) (hN : 0 < N₀) (hg : 0 < g) (F₀ : ℝ) :
    ∀ᶠ k in 𝓝[>] 0, ∃ s : ℝ, 1 < s ∧
      (chargedMonopole F₀ N₀ g k + F₁ / (1 + F₁ / 3) * s ^ 2) * resonance 1 (s ^ 2) = 1 := by
  filter_upwards [(tendsto_chargedMonopole hN hg F₀).eventually_gt_atTop
    (-(F₁ / (1 + F₁ / 3)))] with k hk
  exact (exists_longitudinal_iff hF).2 (by linarith)

/-- **The plasma frequency has the bare mass**: let `s(k) > 1` solve the longitudinal relation of
the charged liquid at small `k`, and let `ω = s v_F k` with `v_F = p_F/m*`. If
`m*/m = 1 + F₁/3`, then `ω² → 4πg n/m`. -/
theorem tendsto_plasmon_frequency_sq {pF m mstar ħ : ℝ} (hp : 0 < pF) (hħ : 0 < ħ) (hm : 0 < m)
    (hF : -3 < F₁) (hmass : mstar / m = 1 + F₁ / 3) (hg : 0 < g) {s : ℝ → ℝ}
    (hs : ∀ᶠ k in 𝓝[>] 0, 1 < s k ∧
      (chargedMonopole F₀ (fermiDensityOfStates mstar pF ħ) g k + F₁ / (1 + F₁ / 3) * s k ^ 2)
        * resonance 1 (s k ^ 2) = 1) :
    Tendsto (fun k => (s k * (pF / mstar) * k) ^ 2) (𝓝[>] 0)
      (𝓝 (4 * π * g * fermiNumberDensity pF ħ / m)) := by
  set N₀ := fermiDensityOfStates mstar pF ħ with hN0
  set γ := F₁ / (1 + F₁ / 3) with hγ
  have h3 : (0 : ℝ) < 1 + F₁ / 3 := by linarith
  have hms : 0 < mstar := (mass_pos_iff (c := fun _ => F₁) hm hmass).2 hF
  have hN : 0 < N₀ := by
    rw [hN0, fermiDensityOfStates]
    have := pi_pos
    positivity
  have hγ3 : γ < 3 := by
    rw [hγ, div_lt_iff₀ h3]
    linarith
  have hc := tendsto_chargedMonopole hN hg F₀
  -- `r = s²` diverges
  have hrec : ∀ r : ℝ, 1 < r → r * resonance 1 r = 1 / 3 + resonance 2 r := fun r hr => by
    have h := mul_resonance hr 1
    norm_num at h ⊢
    exact h
  have hbig : Tendsto (fun k => s k ^ 2) (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ (hc.atTop_div_const (show (0 : ℝ) < 3 - γ by linarith))
    filter_upwards [hs] with k hk
    obtain ⟨h1, h2⟩ := hk
    have hr : 1 < s k ^ 2 := one_lt_pow₀ h1 two_ne_zero
    have hR := resonance_pos hr 1
    have hlow : 1 / 3 ≤ s k ^ 2 * resonance 1 (s k ^ 2) := by
      rw [hrec _ hr]
      linarith [resonance_pos hr 2]
    have hA : 0 ≤ chargedMonopole F₀ N₀ g k + γ * s k ^ 2 :=
      (pos_of_mul_pos_left (h2 ▸ one_pos) hR.le).le
    have hmul := mul_le_mul_of_nonneg_left hlow hA
    have e : (chargedMonopole F₀ N₀ g k + γ * s k ^ 2) * (s k ^ 2 * resonance 1 (s k ^ 2))
        = s k ^ 2 := by
      linear_combination s k ^ 2 * h2
    rw [e] at hmul
    rw [div_le_iff₀ (by linarith)]
    linarith
  -- `r/F₀ → 1/(3 - γ)`
  have hratio : Tendsto (fun k => s k ^ 2 / chargedMonopole F₀ N₀ g k) (𝓝[>] 0)
      (𝓝 (1 / 3 / (1 - γ * (1 / 3)))) := by
    have h1 := tendsto_mul_resonance_one.comp hbig
    have h2 := h1.div (tendsto_const_nhds.sub (h1.const_mul γ))
      (show (1 : ℝ) - γ * (1 / 3) ≠ 0 by
        have : γ * (1 / 3) < 1 := by linarith
        linarith)
    refine h2.congr' ?_
    have h3' := h1.const_mul γ
    have hlt : γ * (1 / 3) < 1 := by linarith
    filter_upwards [hs, hc.eventually_gt_atTop 0, h3'.eventually_lt_const hlt]
      with k hk hA hne
    obtain ⟨-, hrel⟩ := hk
    simp only [Pi.div_apply, Function.comp_apply] at hne ⊢
    rw [div_eq_div_iff (by linarith) hA.ne']
    linear_combination s k ^ 2 * hrel
  -- `F₀(k) k² → N₀ 4πg`
  have hF0 : Tendsto (fun k => chargedMonopole F₀ N₀ g k * k ^ 2) (𝓝[>] 0)
      (𝓝 (N₀ * (4 * π * g))) := by
    have h : Tendsto (fun k : ℝ => F₀ * k ^ 2 + N₀ * (4 * π * g)) (𝓝[>] 0)
        (𝓝 (N₀ * (4 * π * g))) := by
      have hcont : Continuous fun k : ℝ => F₀ * k ^ 2 + N₀ * (4 * π * g) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with k (hk : 0 < k)
    have := hk.ne'
    rw [chargedMonopole]
    field_simp
  have h := (hratio.mul hF0).mul_const ((pF / mstar) ^ 2)
  have e : 1 / 3 / (1 - γ * (1 / 3)) * (N₀ * (4 * π * g)) * (pF / mstar) ^ 2
      = 4 * π * g * fermiNumberDensity pF ħ / m := by
    have hmstar : mstar = m * (1 + F₁ / 3) := by
      rw [← hmass]
      field_simp
    have h4 : 1 - γ * (1 / 3) = (1 + F₁ / 3)⁻¹ := by
      have : (3 : ℝ) + F₁ ≠ 0 := by linarith
      rw [hγ]
      field_simp
      ring
    rw [h4, hN0, fermiDensityOfStates, fermiNumberDensity, hmstar]
    have := pi_pos.ne'
    have := h3.ne'
    have : (3 : ℝ) + F₁ ≠ 0 := by linarith
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [hc.eventually_gt_atTop 0] with k hA
  have := hA.ne'
  field_simp

end PhysicsMath.CondensedMatter.FermiLiquids
