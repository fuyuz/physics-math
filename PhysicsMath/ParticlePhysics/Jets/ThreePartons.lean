module

public import PhysicsMath.Mathematics.RegulatedTwoPole
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics
public import PhysicsMath.ParticlePhysics.Jets.AmplitudeSquare

/-!
# Three partons in the rest frame of the photon

With `xᵢ = 2Eᵢ/√s` in the rest frame of the virtual photon, `x₁ + x₂ + x₃ = 2`, the summed square
of the amplitude of `γ* → q q̄ g` (`Amplitude.lean`) is

`32 (eQg)² (x₁² + x₂²)/((1-x₁)(1-x₂))`, where `32 = 8 N C_F`, `N = 3`, `C_F = 4/3`.

For a gluon with a mass `μ`, a device that regulates the infrared divergences, there are
corrections of the order of `μ²/s`, and for a gluon of spin zero the shape is
`x₃²/((1-x₁)(1-x₂))`.

## Physical assumptions
Those of `Amplitude.lean`. The virtual photon is treated as a particle at rest and summed over
its polarizations with `-η_μν`. In this frame the Ward identity of the photon says that the time
component of the quark current vanishes, so that the sum is over its three space components; that
the average over the directions of the electron beam gives the same ratio to the rate without
gluon is an input (rotational invariance), not proved here.

## Main definitions
- `totalEnergy`, `energyFractions`

## Main results
- `threePartonSquare_momenta`: **the square of the amplitude**
- `scalarGluonSquare_momenta`
- `quarkPairSquare_momenta`: the square without gluon

## References
- J. Ellis, M. K. Gaillard, G. G. Ross, *Search for gluons in e⁺e⁻ annihilation*,
  Nucl. Phys. B **111**, 253 (1976)
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open Matrix Complex Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Partons
open scoped ComplexConjugate RealInnerProductSpace

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-! ### In the rest frame of the photon -/

/-- The total energy of a massless quark of momentum `p`, an antiquark of momentum `q` and a
gluon of mass `μ` and momentum `-p - q`. -/
noncomputable def totalEnergy (μ : ℝ) (p q : Momentum) : ℝ :=
  particleEnergy 0 p + particleEnergy 0 q + particleEnergy μ (-p - q)

/-- The fractions `xᵢ = 2Eᵢ/E` of the energy `E` for the quark and the antiquark. -/
noncomputable def energyFractions (μ : ℝ) (p q : Momentum) : ℝ × ℝ :=
  (2 * ‖p‖ / totalEnergy μ p q, 2 * ‖q‖ / totalEnergy μ p q)

/-- The invariants of the momenta by the fractions of the energy. -/
private theorem invariants {μ : ℝ} {p q : Momentum} (hE : 0 < totalEnergy μ p q) :
    let k := fourMomentum μ (-p - q)
    let p₁ := fourMomentum 0 p
    let p₂ := fourMomentum 0 q
    let E := totalEnergy μ p q
    let a := 1 - (energyFractions μ p q).1
    let b := 1 - (energyFractions μ p q).2
    let β := μ ^ 2 / E ^ 2
    minkowski p₁ p₂ = E ^ 2 * (1 - a - b + β) / 2 ∧ minkowski p₁ k = E ^ 2 * (b - β) / 2 ∧
      minkowski p₂ k = E ^ 2 * (a - β) / 2 ∧ minkowski k k = E ^ 2 * β ∧
      minkowski p₁ p₁ = 0 ∧ minkowski p₂ p₂ = 0 := by
  intro k p₁ p₂ E a b β
  have hE0 : E ≠ 0 := hE.ne'
  have hk : ‖-p - q‖ = ‖p + q‖ := by rw [← norm_neg, neg_sub, sub_neg_eq_add, add_comm]
  have h3 : particleEnergy μ (-p - q) = E - ‖p‖ - ‖q‖ := by
    simp only [E, totalEnergy, particleEnergy_massless]
    ring
  have hip : ⟪p, q⟫ = ((E - ‖p‖ - ‖q‖) ^ 2 - μ ^ 2 - ‖p‖ ^ 2 - ‖q‖ ^ 2) / 2 := by
    rw [← h3, particleEnergy_sq, hk, norm_add_sq_real]
    ring
  have h1 : ⟪p, -p - q⟫ = -‖p‖ ^ 2 - ⟪p, q⟫ := by
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have h2 : ⟪q, -p - q⟫ = -‖q‖ ^ 2 - ⟪p, q⟫ := by
    rw [inner_sub_right, inner_neg_right, real_inner_self_eq_norm_sq, real_inner_comm q p]
    ring
  have ha : a = 1 - 2 * ‖p‖ / E := rfl
  have hb : b = 1 - 2 * ‖q‖ / E := rfl
  have hβ : β = μ ^ 2 / E ^ 2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [minkowski_massless, hip, ha, hb, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum, particleEnergy_massless, h3, h1, hip, hb, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum, particleEnergy_massless, h3, h2, hip, ha, hβ]
    field_simp
    ring
  · rw [minkowski_fourMomentum_self, hβ]
    field_simp
  all_goals rw [minkowski_fourMomentum_self, zero_pow two_ne_zero]

variable {μ : ℝ} {p q : Momentum}

/-- **The square of the amplitude** in the rest frame of the photon, for a gluon of mass `μ`:
`32 c² [((x₁+β)² + (x₂+β)²)/((1-x₁)(1-x₂)) - β (1/(1-x₁)² + 1/(1-x₂)²)]`, `β = μ²/E²`. At the
poles `x₁ = 1` and `x₂ = 1` a propagator is infinite; there the equation only compares the values
that Lean gives to both sides, with `1/0 = 0`. -/
theorem threePartonSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 q)) (hE : 0 < totalEnergy μ p q) :
    threePartonSquare γ c (fourMomentum 0 p) (fourMomentum 0 q) (fourMomentum μ (-p - q)) u v
      = 32 * c ^ 2 * regulatedPoles (μ ^ 2 / totalEnergy μ p q ^ 2) (energyFractions μ p q) := by
  obtain ⟨d12, d1k, d2k, dkk, d11, d22⟩ := invariants (μ := μ) hE
  rw [threePartonSquare_eq h hcard c hu hv]
  have hE0 := hE.ne'
  simp only [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum μ (-p - q)),
    minkowski_comm (fourMomentum 0 q) (fourMomentum 0 p), d12, d1k, d2k, dkk, d11, d22,
    regulatedPoles]
  set x₁ := (energyFractions μ p q).1
  set x₂ := (energyFractions μ p q).2
  set E := totalEnergy μ p q
  have e1 : 0 + E ^ 2 * (1 - x₂ - μ ^ 2 / E ^ 2) / 2
      + (E ^ 2 * (1 - x₂ - μ ^ 2 / E ^ 2) / 2 + E ^ 2 * (μ ^ 2 / E ^ 2))
      = E ^ 2 * (1 - x₂) := by ring
  have e2 : 0 + E ^ 2 * (1 - x₁ - μ ^ 2 / E ^ 2) / 2
      + (E ^ 2 * (1 - x₁ - μ ^ 2 / E ^ 2) / 2 + E ^ 2 * (μ ^ 2 / E ^ 2))
      = E ^ 2 * (1 - x₁) := by ring
  rw [e1, e2]
  -- at a pole both sides keep the same terms, with `0⁻¹ = 0`
  rcases eq_or_ne x₁ 1 with h1 | h1 <;> rcases eq_or_ne x₂ 1 with h2 | h2
  · simp [h1, h2]
  · have hb : 1 - x₂ ≠ 0 := sub_ne_zero.2 h2.symm
    simp only [h1, sub_self, mul_zero, zero_mul, _root_.inv_zero, zero_pow two_ne_zero, div_zero]
    field_simp
    ring
  · have ha : 1 - x₁ ≠ 0 := sub_ne_zero.2 h1.symm
    simp only [h2, sub_self, mul_zero, _root_.inv_zero, zero_pow two_ne_zero, div_zero]
    field_simp
    ring
  · have ha : 1 - x₁ ≠ 0 := sub_ne_zero.2 h1.symm
    have hb : 1 - x₂ ≠ 0 := sub_ne_zero.2 h2.symm
    field_simp
    ring

/-- **The square for the gluon of spin zero**: `16 c² x₃²/((1-x₁)(1-x₂))`. At the poles the equation
only compares the values that Lean gives to both sides, with `1/0 = 0`. -/
theorem scalarGluonSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (c : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 q)) (hE : 0 < totalEnergy 0 p q) :
    scalarGluonSquare γ c (fourMomentum 0 p) (fourMomentum 0 q) (fourMomentum 0 (-p - q)) u v
      = 16 * c ^ 2 * scalarPoles (energyFractions 0 p q) := by
  obtain ⟨d12, d1k, d2k, dkk, d11, d22⟩ := invariants (μ := 0) hE
  rw [scalarGluonSquare_eq h hcard c hu hv]
  have hE0 := hE.ne'
  simp only [map_add, LinearMap.add_apply, minkowski_comm (fourMomentum 0 (-p - q)),
    minkowski_comm (fourMomentum 0 q) (fourMomentum 0 p), d12, d1k, d2k, dkk, d11, d22,
    scalarPoles]
  set x₁ := (energyFractions 0 p q).1
  set x₂ := (energyFractions 0 p q).2
  set E := totalEnergy 0 p q
  simp only [zero_pow two_ne_zero, zero_div, mul_zero, sub_zero, add_zero, zero_add]
  rcases eq_or_ne x₁ 1 with h1 | h1 <;> rcases eq_or_ne x₂ 1 with h2 | h2
  · simp [h1, h2]
  · have hb : 1 - x₂ ≠ 0 := sub_ne_zero.2 h2.symm
    simp only [h1, sub_self, mul_zero, zero_mul, div_zero]
    field_simp
    ring
  · have ha : 1 - x₁ ≠ 0 := sub_ne_zero.2 h1.symm
    simp only [h2, sub_self, mul_zero, div_zero]
    field_simp
    ring
  · have ha : 1 - x₁ ≠ 0 := sub_ne_zero.2 h1.symm
    have hb : 1 - x₂ ≠ 0 := sub_ne_zero.2 h2.symm
    field_simp
    ring

/-- **The square without gluon** for a quark and an antiquark with opposite momenta:
`48 (eQ)² |p|²`. -/
theorem quarkPairSquare_momenta (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e : ℝ)
    {u v : Fin 2 → n → ℂ} (hu : spinSum γ u = slash γ (fourMomentum 0 p))
    (hv : spinSum γ v = slash γ (fourMomentum 0 (-p))) :
    quarkPairSquare γ e u v = 48 * e ^ 2 * ‖p‖ ^ 2 := by
  rw [quarkPairSquare_eq h hcard e hu hv, minkowski_massless, norm_neg, inner_neg_right,
    real_inner_self_eq_norm_sq]
  ring

end PhysicsMath.ParticlePhysics.Jets
