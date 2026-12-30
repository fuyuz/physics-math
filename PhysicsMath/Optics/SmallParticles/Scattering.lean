module

public import PhysicsMath.Electromagnetism.GuidedWaves.MeanValues
public import PhysicsMath.Electromagnetism.Matter.DielectricSphere
public import PhysicsMath.Electromagnetism.Radiation.Larmor
public import PhysicsMath.Optics.Interfaces.Vacuum

/-!
# Scattering of light by a small particle

A plane wave induces in a small particle the dipole moment `p = α(ω) E₀`, and the dipole radiates.
The cross section, the scattered power over the incoming flux, is `σ = ω⁴|α|²/(6π)`. Polarized
light is scattered with `dσ/dΩ = (ω⁴|α|²/16π²) |n × ê|²`, unpolarized light with
`(ω⁴|α|²/32π²)(1 + cos²θ)`, and at right angles it is then completely polarized. For a small
dielectric sphere `σ = (8π/3) ω⁴ a⁶ ((ε-1)/(ε+2))²`: blue light of `400 nm` is scattered more than
nine times as strongly as red light of `700 nm`.

## Physical assumptions
- **Maxwell's equations**: the incoming wave is a plane wave of the vacuum, the radiation is the
  field of a point dipole (`Radiation/Dipole.lean`).
- **A polarizability**: the particle is small compared with the wavelength and acts as a dipole
  `p = α(ω) E₀` at its place; `α` is an input that describes the particle.
- For the sphere the dipole moment is that in a static field (quasi-static approximation), and `ε`
  is taken as independent of the frequency in the comparison of colours.

Heaviside–Lorentz units with `c = 1`. Monochromatic quantities are `Re (p e^{-iωt})`.

## Main definitions
- `oscillating p ω`, `meanScatteredPower p ω r`, `incidentIntensity E₀`
- `crossSection α ω`, `spherePolarizability a ε`

## Main results
- `average_radiatedPower_oscillating`: the mean power is `ω⁴|p|²/(12π)`
- `average_incidentFlux`: the plane wave and its flux `|E₀|²/2`
- `scatteredPower_div_intensity`: `σ = ω⁴|α|²/(6π)`
- `average_angularPower_oscillating`, `differential_polarized`, `differential_unpolarized`
- `polarized_at_right_angle`, `tendsto_radius_smul_dipoleElectricField`
- `crossSection_sphere`, `blue_sky`

Not covered: particles that are not small (Mie).

## References
- J. D. Jackson, *Classical Electrodynamics*, §10.1
- J. W. Strutt (Lord Rayleigh), *On the light from the sky, its polarization and colour*,
  Phil. Mag. **41**, 107 (1871)
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §78
-/

@[expose] public section

open MeasureTheory Filter Matrix Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Electromagnetism PhysicsMath.Electromagnetism.Radiation
open PhysicsMath.Electromagnetism.GuidedWaves PhysicsMath.Optics.Interfaces
open scoped Topology ComplexConjugate Real

namespace PhysicsMath.Optics.SmallParticles

variable {ω α' r : ℝ} {p : Fin 3 → ℂ} {n : Fin 3 → ℝ}

/-- The real oscillating vector `Re (p e^{-iωt})` with the complex amplitude `p`. -/
noncomputable def oscillating (p : Fin 3 → ℂ) (ω : ℝ) : ℝ → Fin 3 → ℝ :=
  fun t i => (p i * cexp (-(I * ω * t))).re

theorem hasDerivAt_oscillating (p : Fin 3 → ℂ) (ω t : ℝ) :
    HasDerivAt (oscillating p ω) (oscillating (fun i => -(I * ω) * p i) ω t) t := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h := ((((hasDerivAt_id t).ofReal_comp).const_mul (I * ω)).neg.cexp.const_mul (p i))
  refine (reCLM.hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  simp only [reCLM_apply, id, Pi.neg_apply, ofReal_one, mul_one, oscillating]
  congr 1
  ring

theorem deriv_oscillating (p : Fin 3 → ℂ) (ω : ℝ) :
    deriv (oscillating p ω) = oscillating (fun i => -(I * ω) * p i) ω :=
  funext fun t => (hasDerivAt_oscillating p ω t).deriv

theorem deriv_deriv_oscillating (p : Fin 3 → ℂ) (ω t : ℝ) :
    deriv (deriv (oscillating p ω)) t = -(ω ^ 2) • oscillating p ω t := by
  rw [deriv_oscillating, deriv_oscillating]
  funext i
  have e : -(I * ω) * (-(I * ω) * p i) = ((-(ω ^ 2) : ℝ) : ℂ) * p i := by
    push_cast
    linear_combination (ω : ℂ) ^ 2 * p i * I_sq
  simp only [oscillating, Pi.smul_apply, smul_eq_mul, e, mul_assoc, re_ofReal_mul]

theorem contDiff_oscillating (p : Fin 3 → ℂ) (ω : ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (oscillating p ω) :=
  contDiff_pi.2 fun _ => reCLM.contDiff.comp
    (contDiff_const.mul (contDiff_const.mul ofRealCLM.contDiff).neg.cexp)

theorem periodic_oscillating (p : Fin 3 → ℂ) (hω : ω ≠ 0) :
    Function.Periodic (oscillating p ω) (2 * π / ω) := by
  intro t
  funext i
  have e : -(I * ω * ((t + 2 * π / ω : ℝ) : ℂ)) = -(I * ω * t) + -(2 * π * I) := by
    have : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
    push_cast
    field_simp
    ring
  simp only [oscillating, e, exp_add, exp_neg (2 * π * I), exp_two_pi_mul_I, inv_one, mul_one]

/-- The mean of `|Re (p e^{-iωt})|²` over a period is `|p|²/2`. -/
theorem average_radiusSq_oscillating (p : Fin 3 → ℂ) (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..2 * π / ω, radiusSq (oscillating p ω t)) / (2 * π / ω)
      = (∑ i, normSq (p i)) / 2 := by
  have hi : ∀ i : Fin 3, IntervalIntegrable
      (fun t => oscillating p ω t i * oscillating p ω t i) volume 0 (2 * π / ω) := fun i => by
    have := (continuous_apply i).comp (contDiff_oscillating p ω (m := 0)).continuous
    exact (this.mul this).intervalIntegrable _ _
  have e : ∀ t, radiusSq (oscillating p ω t) = ∑ i, oscillating p ω t i * oscillating p ω t i :=
    fun t => Finset.sum_congr rfl fun i _ => sq _
  simp only [e]
  rw [intervalIntegral.integral_finsetSum fun i _ => hi i, div_eq_inv_mul, Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [show normSq (p i) = (p i * conj (p i)).re by rw [mul_conj, ofReal_re]]
  exact timeAverage_re_mul_re hω (p i) (p i)

/-- The mean power that the dipole `Re (p e^{-iωt})` sends through the sphere of radius `r`. -/
noncomputable def meanScatteredPower (p : Fin 3 → ℂ) (ω r : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..2 * π / ω, radiatedPower (oscillating p ω) t r) / (2 * π / ω)

/-- The mean power of an oscillating dipole is `ω⁴|p|²/(12π)`, through every sphere. -/
theorem average_radiatedPower_oscillating (p : Fin 3 → ℂ) (hω : ω ≠ 0) (hr : 0 < r) :
    meanScatteredPower p ω r = ω ^ 4 * (∑ i, normSq (p i)) / (12 * π) := by
  have e : ∀ t, radiusSq (deriv (deriv (oscillating p ω)) t)
      = ω ^ 4 * radiusSq (oscillating p ω t) := fun t => by
    rw [deriv_deriv_oscillating]
    simp only [radiusSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [meanScatteredPower, average_radiatedPower (contDiff_oscillating p ω)
    (periodic_oscillating p hω) hr]
  simp only [e]
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, average_radiusSq_oscillating p hω]
  ring

/-- The mean energy flux `|E₀|²/2` of a plane wave with the amplitude `E₀`. -/
noncomputable def incidentIntensity (E₀ : Fin 3 → ℂ) : ℝ :=
  (∑ i, normSq (E₀ i)) / 2

/-- **The incoming wave**: for a unit vector `k` and `E₀ ⊥ k` the plane wave with
`E = E₀ e^{iω(k·x - t)}`, `B = k × E` solves Maxwell's equations of the vacuum, and its mean energy
flux along `k` at the place of the particle is `|E₀|²/2`. -/
theorem average_incidentFlux {k : Fin 3 → ℝ} (hk : k ⬝ᵥ k = 1) {E₀ : Fin 3 → ℂ}
    (hE : (fun i => (k i : ℂ)) ⬝ᵥ E₀ = 0) (hω : ω ≠ 0) :
    (∀ x, MaxwellAt vacuum (planeWave (fun i => ω * k i) ω E₀)
        (planeWave (fun i => ω * k i) ω ((fun i => (k i : ℂ)) ⨯₃ E₀)) x) ∧
      (2 * π / ω)⁻¹ * ∫ t in (0 : ℝ)..2 * π / ω,
          (realField ω E₀ t ⨯₃ realField ω ((fun i => (k i : ℂ)) ⨯₃ E₀) t) ⬝ᵥ k
        = incidentIntensity E₀ := by
  set κ : Fin 3 → ℂ := fun i => (k i : ℂ) with hκ
  have hκκ : κ ⬝ᵥ κ = 1 := by
    have := congrArg (fun x : ℝ => (x : ℂ)) hk
    simpa [dotProduct, hκ] using this
  have eκ : (fun i => (ω : ℂ) * k i) = (ω : ℂ) • κ := rfl
  refine ⟨fun x => (maxwellAt_planeWave_iff ..).2 ?_, ?_⟩
  · rw [eκ]
    refine ⟨by rw [smul_dotProduct, hE, smul_zero], ?_, ?_, ?_⟩
    · rw [map_smul, LinearMap.smul_apply, cross_cross_self, hE, hκκ, zero_smul, one_smul, zero_sub,
        smul_neg]
      simp [vacuum]
    · rw [smul_dotProduct, dot_self_cross, smul_zero]
    · rw [map_smul, LinearMap.smul_apply]
  · have hi : ∀ i : Fin 3, IntervalIntegrable
        (fun t => (realField ω E₀ t ⨯₃ realField ω (κ ⨯₃ E₀) t) i * k i) volume 0
          (2 * π / ω) := fun i => by
      refine Continuous.intervalIntegrable ?_ _ _
      have h : ∀ (a : Fin 3 → ℂ) (j : Fin 3), Continuous fun t => realField ω a t j :=
        fun a j => (continuous_apply j).comp (contDiff_oscillating a ω (m := 0)).continuous
      refine Continuous.mul ?_ continuous_const
      fin_cases i <;> exact ((h _ _).mul (h _ _)).sub ((h _ _).mul (h _ _))
    simp only [dotProduct]
    rw [intervalIntegral.integral_finsetSum fun i _ => hi i, Finset.mul_sum]
    simp only [intervalIntegral.integral_mul_const, ← mul_assoc, average_flux hω]
    have hE' := congrArg conj hE
    simp only [dotProduct, Fin.sum_univ_three, hκ, map_add, map_mul, conj_ofReal, map_zero] at hE'
    have hk' : k 0 * k 0 + k 1 * k 1 + k 2 * k 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using hk
    have hE'' : (k 0 : ℂ) * E₀ 0 + k 1 * E₀ 1 + k 2 * E₀ 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three, hκ] using hE
    have key : ∑ i, meanFlux E₀ (κ ⨯₃ E₀) i * k i = (∑ i, normSq (E₀ i)) / 2 := by
      have h : ∑ i, (E₀ ⨯₃ star (κ ⨯₃ E₀)) i * (k i : ℂ) = ∑ i, E₀ i * conj (E₀ i) := by
        simp only [Fin.sum_univ_three, cross_apply, Pi.star_apply, RCLike.star_def, hκ,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, map_sub, map_mul,
          conj_ofReal]
        have hk'' : (k 0 : ℂ) * k 0 + k 1 * k 1 + k 2 * k 2 = 1 := by exact_mod_cast hk'
        linear_combination (E₀ 0 * conj (E₀ 0) + E₀ 1 * conj (E₀ 1) + E₀ 2 * conj (E₀ 2)) * hk''
          - (k 0 * conj (E₀ 0) + k 1 * conj (E₀ 1) + k 2 * conj (E₀ 2)) * hE''
      have h' := congrArg re h
      simp only [re_sum, re_mul_ofReal, mul_conj, ofReal_re] at h'
      rw [← h', Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [meanFlux, div_mul_eq_mul_div]
    exact key

/-- The scattering cross section `ω⁴|α|²/(6π)` of a particle with the polarizability `α`. -/
noncomputable def crossSection (α : ℂ) (ω : ℝ) : ℝ :=
  ω ^ 4 * normSq α / (6 * π)

/-- **The cross section**: the mean power of the induced dipole `α E₀` divided by the flux of the
incoming wave is `ω⁴|α|²/(6π)`. -/
theorem scatteredPower_div_intensity (α : ℂ) {E₀ : Fin 3 → ℂ} (hE : E₀ ≠ 0) (hω : ω ≠ 0)
    (hr : 0 < r) :
    meanScatteredPower (α • E₀) ω r / incidentIntensity E₀ = crossSection α ω := by
  have h0 : ∑ i, normSq (E₀ i) ≠ 0 := fun h => hE <| funext fun i =>
    normSq_eq_zero.1 <| (Finset.sum_eq_zero_iff_of_nonneg fun j _ => normSq_nonneg (E₀ j)).1 h i
      (Finset.mem_univ i)
  rw [average_radiatedPower_oscillating _ hω hr, incidentIntensity, crossSection]
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  field_simp
  ring

/-- **The angular distribution**: the limit `r² S · n` of the flux per solid angle of the
oscillating dipole (`tendsto_angularPower`) has the mean `ω⁴|n × p|²/(32π²)`. -/
theorem average_angularPower_oscillating (p : Fin 3 → ℂ) (hω : ω ≠ 0) (hn : n ⬝ᵥ n = 1) :
    (∀ t, Tendsto (fun r => r ^ 2 *
        (poyntingVector (dipolePotential (oscillating p ω)) (Fin.cons (t + r) (r • n)) ⬝ᵥ n))
        atTop (𝓝 (radiusSq (n ⨯₃ deriv (deriv (oscillating p ω)) t) / (16 * π ^ 2)))) ∧
      (∫ t in (0 : ℝ)..2 * π / ω,
          radiusSq (n ⨯₃ deriv (deriv (oscillating p ω)) t) / (16 * π ^ 2)) / (2 * π / ω)
        = ω ^ 4 * (∑ i, normSq (((fun j => (n j : ℂ)) ⨯₃ p) i)) / (32 * π ^ 2) := by
  refine ⟨fun t => tendsto_angularPower (contDiff_oscillating p ω) hn t, ?_⟩
  set q := (fun j => (n j : ℂ)) ⨯₃ p with hq
  have c : ∀ t, n ⨯₃ oscillating p ω t = oscillating q ω t := fun t => by
    funext i
    fin_cases i <;>
      simp [hq, oscillating, cross_apply, mul_re, mul_im] <;> ring
  have e : ∀ t, radiusSq (n ⨯₃ deriv (deriv (oscillating p ω)) t)
      = ω ^ 4 * radiusSq (oscillating q ω t) := fun t => by
    rw [deriv_deriv_oscillating, map_smul, c]
    simp only [radiusSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, div_right_comm,
    mul_div_assoc, average_radiusSq_oscillating q hω]
  ring

/-- For real vectors `|n × (α E e)|² = |α|²|E|² |n × e|²`. -/
private theorem sum_normSq_cross_smul (n e : Fin 3 → ℝ) (c : ℂ) :
    ∑ i, normSq (((fun j => (n j : ℂ)) ⨯₃ (c • fun j => (e j : ℂ))) i)
      = normSq c * radiusSq (n ⨯₃ e) := by
  have h : ∀ i, ((fun j => (n j : ℂ)) ⨯₃ (c • fun j => (e j : ℂ))) i = c * ((n ⨯₃ e) i : ℂ) := by
    intro i
    fin_cases i <;> simp [cross_apply]
  simp only [h, map_mul, normSq_ofReal, radiusSq, sq, Finset.mul_sum]

/-- **Polarized light**: for the incoming amplitude `E e` with a real unit vector `e` the power per
solid angle divided by the flux is `(ω⁴|α|²/16π²) |n × e|²`. -/
theorem differential_polarized (α E : ℂ) (hE : E ≠ 0) {e : Fin 3 → ℝ} (he : e ⬝ᵥ e = 1) :
    ω ^ 4 * (∑ i, normSq (((fun j => (n j : ℂ)) ⨯₃ (α • E • fun j => (e j : ℂ))) i))
        / (32 * π ^ 2) / incidentIntensity (E • fun j => (e j : ℂ))
      = ω ^ 4 * normSq α / (16 * π ^ 2) * radiusSq (n ⨯₃ e) := by
  have h1 : ∑ i, normSq ((E • fun j => (e j : ℂ)) i) = normSq E := by
    have : e 0 * e 0 + e 1 * e 1 + e 2 * e 2 = 1 := by
      simpa [dotProduct, Fin.sum_univ_three] using he
    simp only [Pi.smul_apply, smul_eq_mul, map_mul, normSq_ofReal, Fin.sum_univ_three]
    linear_combination normSq E * this
  have hE' : normSq E ≠ 0 := fun h => hE (normSq_eq_zero.1 h)
  rw [smul_smul, sum_normSq_cross_smul, incidentIntensity, h1, map_mul]
  field_simp
  ring

/-- **Unpolarized light**, the mean over two orthogonal polarizations `e₁, e₂` perpendicular to the
direction `k` of incidence: `(ω⁴|α|²/32π²) (1 + cos²θ)` with `cos θ = n · k`. -/
theorem differential_unpolarized (α : ℝ) {k e₁ e₂ : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (hk : k ⬝ᵥ k = 1) (h1 : e₁ ⬝ᵥ e₁ = 1) (h2 : e₂ ⬝ᵥ e₂ = 1) (h12 : e₁ ⬝ᵥ e₂ = 0)
    (h1k : e₁ ⬝ᵥ k = 0) (h2k : e₂ ⬝ᵥ k = 0) :
    (ω ^ 4 * α / (16 * π ^ 2) * radiusSq (n ⨯₃ e₁)
        + ω ^ 4 * α / (16 * π ^ 2) * radiusSq (n ⨯₃ e₂)) / 2
      = ω ^ 4 * α / (32 * π ^ 2) * (1 + (n ⬝ᵥ k) ^ 2) := by
  set M : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![e₁, e₂, k] with hM
  have hMM : M * Mᵀ = 1 := by
    have h21 : e₂ ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h12]
    have hk1 : k ⬝ᵥ e₁ = 0 := by rw [dotProduct_comm, h1k]
    have hk2 : k ⬝ᵥ e₂ = 0 := by rw [dotProduct_comm, h2k]
    ext i j
    have : (M * Mᵀ) i j = M i ⬝ᵥ M j := Matrix.mul_apply' ..
    rw [this]
    fin_cases i <;> fin_cases j <;> simp [hM] <;> assumption
  have hMM' : Mᵀ * M = 1 := mul_eq_one_comm.1 hMM
  have parseval : (e₁ ⬝ᵥ n) ^ 2 + (e₂ ⬝ᵥ n) ^ 2 + (k ⬝ᵥ n) ^ 2 = 1 := by
    have h : (M *ᵥ n) ⬝ᵥ (M *ᵥ n) = n ⬝ᵥ n := by
      rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hMM', one_mulVec]
    rw [hn] at h
    have e : (M *ᵥ n) ⬝ᵥ (M *ᵥ n)
        = (e₁ ⬝ᵥ n) ^ 2 + (e₂ ⬝ᵥ n) ^ 2 + (k ⬝ᵥ n) ^ 2 := by
      simp only [dotProduct, Fin.sum_univ_three, mulVec, hM, of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, sq]
    rw [← e, h]
  have lagrange : ∀ e : Fin 3 → ℝ, e ⬝ᵥ e = 1 → radiusSq (n ⨯₃ e) = 1 - (e ⬝ᵥ n) ^ 2 := by
    intro e he
    have h := cross_dot_cross n e n e
    rw [hn, he, dotProduct_comm n e] at h
    have r : radiusSq (n ⨯₃ e) = (n ⨯₃ e) ⬝ᵥ (n ⨯₃ e) := Finset.sum_congr rfl fun i _ => sq _
    rw [r, h]
    ring
  rw [lagrange e₁ h1, lagrange e₂ h2, dotProduct_comm n k]
  linear_combination -(ω ^ 4 * α / (32 * π ^ 2)) * parseval

/-- **At right angles the scattered light is completely polarized**: for `n ⊥ k` the transverse
part `e - (n·e) n` of every incoming polarization `e ⊥ k` points along `u = k × n`. -/
theorem polarized_at_right_angle {k e : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (hk : k ⬝ᵥ k = 1)
    (hnk : n ⬝ᵥ k = 0) (he : k ⬝ᵥ e = 0) :
    e - (n ⬝ᵥ e) • n = ((k ⨯₃ n) ⬝ᵥ e) • (k ⨯₃ n) := by
  have hkn : k ⬝ᵥ n = 0 := by rw [dotProduct_comm, hnk]
  have h1 : (k ⨯₃ n) ⨯₃ ((k ⨯₃ n) ⨯₃ e)
      = ((k ⨯₃ n) ⬝ᵥ e) • (k ⨯₃ n) - ((k ⨯₃ n) ⬝ᵥ (k ⨯₃ n)) • e := by
    rw [cross_cross_eq_smul_sub_smul', dotProduct_comm (k ⨯₃ n) e]
  have h2 : (k ⨯₃ n) ⬝ᵥ (k ⨯₃ n) = 1 := by
    rw [cross_dot_cross, hk, hn, hkn, hnk]
    ring
  have h3 : (k ⨯₃ n) ⨯₃ e = -((n ⬝ᵥ e) • k) := by
    rw [cross_cross_eq_smul_sub_smul, he, zero_smul, zero_sub]
  have h4 : (k ⨯₃ n) ⨯₃ k = n := by
    rw [cross_cross_eq_smul_sub_smul, hk, one_smul, hnk, zero_smul, sub_zero]
  rw [h2, one_smul, h3, map_neg, map_smul, h4] at h1
  rw [eq_sub_iff_add_eq] at h1
  rw [← h1]
  abel

/-- The far electric field of a dipole: `r E → ((n·p̈) n - p̈)/(4π)`, the transverse part of the
second derivative of the dipole moment. -/
theorem tendsto_radius_smul_dipoleElectricField (q v a : Fin 3 → ℝ) (hn : n ⬝ᵥ n = 1) :
    Tendsto (fun r : ℝ => r • dipoleElectricField q v a (r • n)) atTop
      (𝓝 ((4 * π)⁻¹ • ((n ⬝ᵥ a) • n - a))) := by
  have hrad : ∀ r : ℝ, 0 < r → radius (r • n) = r := fun r hr => by
    have : radiusSq n = 1 := by
      rw [← hn]
      exact Finset.sum_congr rfl fun i _ => sq _
    rw [radius_smul, abs_of_pos hr, radius, this, Real.sqrt_one, mul_one]
  refine tendsto_pi_nhds.2 fun i => ?_
  have h : Tendsto (fun s : ℝ => (4 * π)⁻¹ * (((n ⬝ᵥ a) * n i - a i)
      + s * (3 * (n ⬝ᵥ v) * n i - v i) + s ^ 2 * (3 * (n ⬝ᵥ q) * n i - q i))) (𝓝 0)
      (𝓝 ((4 * π)⁻¹ * ((n ⬝ᵥ a) * n i - a i))) := by
    refine Continuous.tendsto' (by fun_prop) _ _ (by ring)
  refine (h.comp tendsto_inv_atTop_zero).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp, Pi.smul_apply, dipoleElectricField, hrad r hr, smul_dotProduct,
    smul_eq_mul]
  field_simp

/-- The polarizability `4πa³(ε-1)/(ε+2)` of a small dielectric sphere of radius `a`. -/
noncomputable def spherePolarizability (a ε : ℝ) : ℝ :=
  4 * π * a ^ 3 * ((ε - 1) / (ε + 2))

/-- The dipole moment of the dielectric sphere in a static field `E₀` is `α E₀`. -/
theorem sphere_dipoleMoment {a : ℝ} (ha : 0 < a) (ε : ℝ) (E₀ : Electrostatics.Space)
    (i : Fin 3) :
    ∫ x in {x : Electrostatics.Space | radius x < a},
        (ε - 1) * Electrostatics.negGrad (Matter.potentialInside ε E₀) x i
      = spherePolarizability a ε * E₀ i :=
  Matter.integral_polarization_sphere ha ε E₀ i

/-- **Rayleigh scattering by a small sphere**: `σ = (8π/3) ω⁴ a⁶ ((ε-1)/(ε+2))²`. -/
theorem crossSection_sphere (a ε ω : ℝ) :
    crossSection (spherePolarizability a ε) ω
      = 8 * π / 3 * ω ^ 4 * a ^ 6 * ((ε - 1) / (ε + 2)) ^ 2 := by
  rw [crossSection, spherePolarizability, normSq_ofReal]
  field_simp
  ring

/-- **The blue of the sky**: with a polarizability that does not depend on the colour, light of the
wavelength `400 nm` is scattered `(7/4)⁴ > 9` times as strongly as light of `700 nm`. The unit of
length `ℓ` is arbitrary. -/
theorem blue_sky {α : ℂ} (hα : α ≠ 0) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    crossSection α (2 * π / (400 * ℓ)) / crossSection α (2 * π / (700 * ℓ)) = (7 / 4) ^ 4 ∧
      (9 : ℝ) < (7 / 4) ^ 4 := by
  have h : normSq α ≠ 0 := fun h => hα (normSq_eq_zero.1 h)
  refine ⟨?_, by norm_num⟩
  rw [crossSection, crossSection]
  field_simp
  ring

end PhysicsMath.Optics.SmallParticles
