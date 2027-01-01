module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.CondensedMatter.Electrons.FreeElectronGas
public import PhysicsMath.CondensedMatter.FermiLiquids.Stability

/-!
# Compressibility, susceptibility and specific heat of a Fermi liquid

A chemical potential raised by `δμ`, or a magnetic field `B`, displaces the Fermi surface. The
functional of `Stability.lean` with the linear term of the field,

`(N₀/2) [⟨u²⟩ + ⟨⟨F u u⟩⟩] - N₀ h ⟨u⟩`,

has the single minimum `u = h/(1 + F₀)` if the surface is stable. Hence `∂n/∂μ = N₀/(1 + F₀ˢ)`
and `χ = μ_B² N₀/(1 + F₀ᵃ)`: the interaction changes the response of the free gas by one number,
and the susceptibility diverges as `F₀ᵃ → -1`, which is Stoner's ferromagnetic instability
(`Electrons/StonerCriterion.lean`, where `F₀ᵃ = -I g(ε_F)/2`). The specific heat at low
temperature is that of the free gas with the mass `m*`.

## Physical assumptions
- Those of `Stability.lean`. A field `h` adds `-N₀ h ⟨u⟩`: the number of particles added by the
  displacement `u` is `N₀ ⟨u⟩`.
- For the compressibility `h = δμ`, `F_l = F_lˢ`. For the susceptibility the surfaces of the two
  spin directions are displaced by `±u`, `h = μ_B B`, `F_l = F_lᵃ`, and the magnetization is
  `μ_B N₀ ⟨u⟩`.
- **The density of states** is `N₀ = m* p_F/(π² ħ³)` per volume (spin ½), and the number density
  is `p_F³/(3π² ħ³)`.
- For the specific heat: at low temperature the entropy is that of an ideal Fermi gas with the
  energies `ħ²k²/2m*`, whose dependence on the temperature does not enter to this order (Landau's
  argument), an input.

## Main definitions
- `fermiDensityOfStates m* p_F ħ`, `fermiNumberDensity p_F ħ`
- `fieldEnergy N₀ c h u`

## Main results
- `fieldEnergy_sub`, `fieldEnergy_lt`, `eq_of_isMinimizer`: **the equilibrium deformation** is
  `h/(1 + F₀)`
- `hasDerivAt_density`: `∂n/∂μ = N₀/(1 + F₀ˢ)`
- `hasDerivAt_magnetization`: `χ = μ_B² N₀/(1 + F₀ᵃ)`
- `tendsto_susceptibility_atTop`: `χ → ∞` as `F₀ᵃ → -1`
- `tendsto_quasiparticleHeatCapacity`: `C/T → (π²/3) N₀`, with `N₀` of the mass `m*`

## Not covered
Positive temperatures beyond the leading order (the term `T³ log T`), finite fields.

## References
- L. D. Landau, *The theory of a Fermi liquid*, Sov. Phys. JETP **3**, 920 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Real Topology

/-- The density of states `m* p_F/(π² ħ³)` per volume at the Fermi surface, spin ½. -/
noncomputable def fermiDensityOfStates (mstar pF ħ : ℝ) : ℝ := mstar * pF / (π ^ 2 * ħ ^ 3)

/-- The number density `p_F³/(3π² ħ³)` of particles of spin ½ with the Fermi momentum `p_F`. -/
noncomputable def fermiNumberDensity (pF ħ : ℝ) : ℝ := pF ^ 3 / (3 * π ^ 2 * ħ ^ 3)

/-- The functional of the energy in a field `h`: `(N₀/2) [⟨u²⟩ + ⟨⟨F u u⟩⟩] - N₀ h ⟨u⟩`. -/
noncomputable def fieldEnergy (N₀ : ℝ) (c : ℕ → ℝ) (h : ℝ) (u : Space3 → ℝ) : ℝ :=
  deformationEnergy N₀ c u - N₀ * h * sphereAverage u

theorem isSphericalHarmonic_const (a : ℝ) : IsSphericalHarmonic 0 fun _ => a := by
  refine ⟨MvPolynomial.C (a : ℂ), ⟨MvPolynomial.isHomogeneous_C _ _, by simp⟩, fun n => ?_⟩
  simp [polyFun]

/-- A uniform displacement is reproduced with the factor `F₀`. -/
theorem interaction_const {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (a : ℝ) {n : Space3}
    (hn : n ⬝ᵥ n = 1) : interaction (legendreKernel c) (fun _ => a) n = c 0 * a := by
  rw [interaction_sphericalHarmonic hc (isSphericalHarmonic_const a) hn]
  simp

/-- The average of the interaction: `⟨⟨F(n·n') u(n')⟩⟩ = F₀ ⟨u⟩`. -/
theorem sphereAverage_interaction {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {u : Space3 → ℝ}
    (hu : Continuous u) :
    (sphereAverage fun n => interaction (legendreKernel c) u n) = c 0 * sphereAverage u := by
  obtain ⟨G, hG, -, hK⟩ := exists_continuous_interaction_eq (E := ℝ)
    (continuous_legendreKernel_on hc)
  have hint : Integrable (Function.uncurry fun n m : Space3 => G (n ⬝ᵥ m) * u m)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := by
    have hcont : Continuous fun p : Space3 × Space3 => G (p.1 ⬝ᵥ p.2) * u p.2 :=
      (hG.comp (continuous_fst.dotProduct continuous_snd)).mul (hu.comp continuous_snd)
    have hS := isCompact_setOf_dotProduct_self_eq_one (d := 3)
    have h := hcont.continuousOn.integrableOn_compact
      (μ := (sphereMeasure 3).prod (sphereMeasure 3)) (hS.prod hS)
    rwa [IntegrableOn, Measure.restrict_eq_self_of_ae_mem] at h
    have h1 := ae_dotProduct_self_eq_one (d := 3)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
      Measure.quasiMeasurePreserving_snd.ae h1] with p hp1 hp2 using ⟨hp1, hp2⟩
  have hone : ∀ m : Space3, m ⬝ᵥ m = 1 →
      ∫ n, G (n ⬝ᵥ m) * u m ∂sphereMeasure 3 = (4 * π) * c 0 * u m := by
    intro m hm
    have h : interaction G (fun _ => (1 : ℝ)) m = c 0 * 1 := by
      rw [← hK _ _ hm, interaction_const hc 1 hm]
    simp only [interaction, sphereAverage, smul_eq_mul, mul_one, dotProduct_comm m] at h
    rw [integral_mul_const, ← h]
    have := pi_pos
    field_simp
  have key : ∫ n, ∫ m, G (n ⬝ᵥ m) * u m ∂sphereMeasure 3 ∂sphereMeasure 3
      = (4 * π) * c 0 * ∫ m, u m ∂sphereMeasure 3 := by
    rw [integral_integral_swap hint, ← integral_const_mul]
    exact integral_congr_ae ((ae_dotProduct_self_eq_one (d := 3)).mono fun m hm => hone m hm)
  have e : (sphereAverage fun n => interaction (legendreKernel c) u n)
      = sphereAverage fun n => interaction G u n :=
    sphereAverage_congr fun n hn => hK u n hn
  rw [e]
  simp only [interaction, sphereAverage, smul_eq_mul]
  rw [integral_const_mul, key]
  have := pi_pos
  field_simp

/-- **Completing the square**: the energy in a field is that of the deformation
`h/(1 + F₀)` plus the form of the difference. -/
theorem fieldEnergy_sub {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (h0 : 1 + c 0 ≠ 0) (N₀ h : ℝ)
    {u : Space3 → ℝ} (hu : Continuous u) :
    fieldEnergy N₀ c h u - fieldEnergy N₀ c h (fun _ => h / (1 + c 0))
      = deformationEnergy N₀ c fun n => u n - h / (1 + c 0) := by
  set a := h / (1 + c 0) with ha
  have hah : a * (1 + c 0) = h := div_mul_cancel₀ h h0
  obtain ⟨G, hG, -, hK⟩ := exists_continuous_interaction_eq (E := ℝ)
    (continuous_legendreKernel_on hc)
  have hKc : Continuous (interaction G u) := continuous_interaction hG hu
  have hint : ∀ f : Space3 → ℝ, Continuous f → Integrable f (sphereMeasure 3) := fun f hf =>
    integrable_sphereMeasure_of_continuous hf
  have hconst : fermiForm (legendreKernel c) (fun _ => a) = (1 + c 0) * a ^ 2 := by
    rw [fermiForm_sphericalHarmonic hc (isSphericalHarmonic_const a), sphereAverage_const]
    simp
  have hdiff : fermiForm (legendreKernel c) (fun n => u n - a)
      = fermiForm (legendreKernel c) u - 2 * h * sphereAverage u + h * a := by
    have e1 : fermiForm (legendreKernel c) (fun n => u n - a)
        = sphereAverage fun n => u n * (u n + interaction G u n) - (a * (1 + c 0)) * u n
          - a * (u n + interaction G u n) + a ^ 2 * (1 + c 0) := by
      refine sphereAverage_congr fun n hn => ?_
      have hsub : interaction (legendreKernel c) (fun n => u n - a) n
          = interaction G u n - c 0 * a := by
        rw [hK _ _ hn, ← interaction_const hc a hn, hK _ _ hn]
        simp only [interaction, sphereAverage, ← smul_sub]
        rw [← integral_sub (integrable_interaction_integrand hG hu n)
          (integrable_interaction_integrand hG continuous_const n)]
        simp only [smul_sub]
      rw [hsub]
      ring
    have e2 : fermiForm (legendreKernel c) u
        = sphereAverage fun n => u n * (u n + interaction G u n) :=
      sphereAverage_congr fun n hn => by rw [hK u n hn]
    have hKavg : (sphereAverage fun n => interaction G u n) = c 0 * sphereAverage u := by
      rw [← sphereAverage_interaction hc hu]
      exact sphereAverage_congr fun n hn => (hK u n hn).symm
    have hw : Continuous fun n => u n * (u n + interaction G u n) := hu.mul (hu.add hKc)
    have hs : Continuous fun n => u n + interaction G u n := hu.add hKc
    have hA : (sphereAverage fun _ : Space3 => a ^ 2 * (1 + c 0)) = a ^ 2 * (1 + c 0) :=
      sphereAverage_const _
    rw [e1, e2]
    simp only [sphereAverage, smul_eq_mul] at hKavg hA ⊢
    rw [integral_add, integral_sub, integral_sub, integral_const_mul, integral_const_mul,
      integral_add (hint u hu) (hint _ hKc)]
    · rw [mul_add, mul_sub, mul_sub, hA]
      linear_combination -a * hKavg
        - (2 * ((4 * π)⁻¹ * ∫ n, u n ∂sphereMeasure 3) - a) * hah
    · exact hint _ hw
    · exact hint _ (continuous_const.mul hu)
    · exact (hint _ hw).sub (hint _ (continuous_const.mul hu))
    · exact hint _ (continuous_const.mul hs)
    · exact ((hint _ hw).sub (hint _ (continuous_const.mul hu))).sub
        (hint _ (continuous_const.mul hs))
    · exact hint _ continuous_const
  simp only [fieldEnergy, deformationEnergy, hconst, hdiff, sphereAverage_const]
  rw [← hah]
  ring

/-- **The equilibrium**: if the surface is stable, every continuous deformation other than the
uniform one `h/(1 + F₀)` has a larger energy. -/
theorem fieldEnergy_lt {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {N₀ : ℝ} (hN : 0 < N₀) (h : ℝ)
    {u : Space3 → ℝ} (hu : Continuous u)
    (hne : ∃ n : Space3, n ⬝ᵥ n = 1 ∧ u n ≠ h / (1 + c 0)) :
    fieldEnergy N₀ c h (fun _ => h / (1 + c 0)) < fieldEnergy N₀ c h u := by
  have h0 : 0 < 1 + c 0 := by
    have := hstab 0
    rw [Nat.cast_zero] at this
    linarith
  rw [← sub_pos, fieldEnergy_sub hc h0.ne' N₀ h hu]
  refine mul_pos (half_pos hN) ((pomeranchuk hc).2 hstab _ (hu.sub continuous_const) ?_)
  obtain ⟨n, hn, h1⟩ := hne
  exact ⟨n, hn, sub_ne_zero.2 h1⟩

/-- A deformation that minimizes the energy in a field is `h/(1 + F₀)` in every direction. -/
theorem eq_of_isMinimizer {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {N₀ : ℝ} (hN : 0 < N₀) {h : ℝ} {u : Space3 → ℝ}
    (hu : Continuous u)
    (hmin : ∀ v : Space3 → ℝ, Continuous v → fieldEnergy N₀ c h u ≤ fieldEnergy N₀ c h v)
    {n : Space3} (hn : n ⬝ᵥ n = 1) : u n = h / (1 + c 0) := by
  by_contra hne
  exact (fieldEnergy_lt hc hstab hN h hu ⟨n, hn, hne⟩).not_ge (hmin _ continuous_const)

private theorem hasDerivAt_of_minimizers {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {N₀ : ℝ} (hN : 0 < N₀) {u : ℝ → Space3 → ℝ}
    (hu : ∀ h, Continuous (u h))
    (hmin : ∀ h, ∀ v : Space3 → ℝ, Continuous v →
      fieldEnergy N₀ c h (u h) ≤ fieldEnergy N₀ c h v) (h : ℝ) :
    HasDerivAt (fun h => sphereAverage (u h)) (1 / (1 + c 0)) h := by
  have e : (fun h => sphereAverage (u h)) = fun h => h / (1 + c 0) := funext fun h => by
    rw [sphereAverage_congr fun n hn => eq_of_isMinimizer hc hstab hN (hu h) (hmin h) hn,
      sphereAverage_const]
  rw [e]
  exact (hasDerivAt_id' h).div_const _

/-- **The compressibility**: let `u(δμ)` be equilibrium deformations. The density `N₀ ⟨u⟩` added
by `δμ` has the derivative `∂n/∂μ = N₀/(1 + F₀ˢ)`. -/
theorem hasDerivAt_density {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {N₀ : ℝ} (hN : 0 < N₀) {u : ℝ → Space3 → ℝ}
    (hu : ∀ h, Continuous (u h))
    (hmin : ∀ h, ∀ v : Space3 → ℝ, Continuous v →
      fieldEnergy N₀ c h (u h) ≤ fieldEnergy N₀ c h v) (δμ : ℝ) :
    HasDerivAt (fun h => N₀ * sphereAverage (u h)) (N₀ / (1 + c 0)) δμ :=
  ((hasDerivAt_of_minimizers hc hstab hN hu hmin δμ).const_mul N₀).congr_deriv (mul_one_div _ _)

/-- **The susceptibility**: let `u(h)` be the equilibrium deformations in the field `h = μ_B B`.
The magnetization `μ_B N₀ ⟨u⟩` has the derivative `χ = μ_B² N₀/(1 + F₀ᵃ)`. -/
theorem hasDerivAt_magnetization {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    (hstab : ∀ l : ℕ, -(2 * (l : ℝ) + 1) < c l) {N₀ : ℝ} (hN : 0 < N₀) {u : ℝ → Space3 → ℝ}
    (hu : ∀ h, Continuous (u h))
    (hmin : ∀ h, ∀ v : Space3 → ℝ, Continuous v →
      fieldEnergy N₀ c h (u h) ≤ fieldEnergy N₀ c h v) (μB B : ℝ) :
    HasDerivAt (fun B => μB * (N₀ * sphereAverage (u (μB * B)))) (μB ^ 2 * N₀ / (1 + c 0)) B := by
  have h := ((hasDerivAt_of_minimizers hc hstab hN hu hmin (μB * B)).comp B
    ((hasDerivAt_id' B).const_mul μB)).const_mul N₀ |>.const_mul μB
  exact h.congr_deriv (by ring)

/-- The susceptibility diverges at the ferromagnetic instability `F₀ᵃ → -1`. -/
theorem tendsto_susceptibility_atTop {μB N₀ : ℝ} (hμ : μB ≠ 0) (hN : 0 < N₀) :
    Tendsto (fun F₀ : ℝ => μB ^ 2 * N₀ / (1 + F₀)) (𝓝[>] (-1)) atTop := by
  have h : Tendsto (fun F₀ : ℝ => 1 + F₀) (𝓝[>] (-1)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hc : Continuous fun F₀ : ℝ => 1 + F₀ := continuous_const.add continuous_id
      simpa using (hc.tendsto (-1)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x (hx : -1 < x)
      show 0 < 1 + x
      linarith
  have hμ2 : 0 < μB ^ 2 * N₀ := mul_pos (by positivity) hN
  exact (h.inv_tendsto_nhdsGT_zero.const_mul_atTop hμ2).congr fun x => by
    rw [Pi.inv_apply, div_eq_mul_inv]

/-- `N₀ = m* p_F/(π² ħ³)` is the density of states of free particles of mass `m*` at the Fermi
energy, per volume. -/
theorem freeDensity_eq_fermiDensityOfStates {V mstar ħ kF : ℝ} (hm : 0 < mstar) (hħ : 0 < ħ)
    (hk : 0 < kF) :
    freeDensity V mstar ħ (fermiEnergy mstar ħ kF)
      = V * fermiDensityOfStates mstar (ħ * kF) ħ := by
  rw [freeDensity_fermiEnergy V hm hħ hk, statesBelow_fermiEnergy V hm hħ hk.le,
    fermiDensityOfStates, fermiEnergy]
  have := pi_pos
  field_simp

/-- **The linear specific heat**: `C/T → (π²/3) V N₀`, with the density of states of the
quasiparticle mass `m*` (`k_B = 1`). -/
theorem tendsto_quasiparticleHeatCapacity {V mstar ħ kF : ℝ} (hV : 0 < V) (hm : 0 < mstar)
    (hħ : 0 < ħ) (hk : 0 < kF) {μ : ℝ → ℝ}
    (level : ∀ᶠ T in 𝓝[>] 0, electronNumber (freeDensity V mstar ħ) (μ T) T
      = statesBelow (freeDensity V mstar ħ) (fermiEnergy mstar ħ kF)) :
    Tendsto (fun T => deriv (fun t => electronEnergy (freeDensity V mstar ħ) (μ t) t) T / T)
      (𝓝[>] 0) (𝓝 (π ^ 2 / 3 * (V * fermiDensityOfStates mstar (ħ * kF) ħ))) := by
  set N := statesBelow (freeDensity V mstar ħ) (fermiEnergy mstar ħ kF) with hNdef
  have hN : 0 < N := by
    rw [hNdef, statesBelow_fermiEnergy V hm hħ hk.le]
    have := pi_pos
    positivity
  have hlim := (tendsto_freeHeatCapacity hV hm hħ hk level).const_mul N
  have e : N * (π ^ 2 / (2 * fermiEnergy mstar ħ kF))
      = π ^ 2 / 3 * (V * fermiDensityOfStates mstar (ħ * kF) ħ) := by
    rw [← freeDensity_eq_fermiDensityOfStates hm hħ hk, freeDensity_fermiEnergy V hm hħ hk,
      ← hNdef]
    have := (fermiEnergy_pos hm hħ hk).ne'
    field_simp
  rw [e] at hlim
  refine hlim.congr fun T => ?_
  rw [← hNdef]
  field_simp

end PhysicsMath.CondensedMatter.FermiLiquids
