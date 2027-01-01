module

public import PhysicsMath.ParticlePhysics.Jets.Thrust
public import PhysicsMath.ParticlePhysics.Jets.ThreePartonRate

/-!
# The distribution of the thrust and the spin of the gluon

For `q q̄ g` without masses the thrust is `T = max(x₁, x₂, x₃) ≥ 2/3`. The rate to events with
`T₁ < T ≤ T₂`, for `2/3 ≤ T₁ ≤ T₂ < 1`, is `Γ₀ ∫_{T₁}^{T₂} (1/σ₀) dσ/dT dT` with

`(1/σ₀) dσ/dT = (C_F α_s/2π) [2(3T²-3T+2)/(T(1-T)) ln((2T-1)/(1-T)) - 3(3T-2)(2-T)/(1-T)]`

for a gluon of spin one, and

`(C_F α'/4π) [2 ln((2T-1)/(1-T)) + (4-3T)(3T-2)/(1-T)]`

for a gluon of spin zero. For `T → 1` the first grows like `-4 ln(1-T)/(1-T)`, the second like
`1/(1-T)` (`tendsto_vectorThrust_one`, `tendsto_scalarThrust_one` in
`Mathematics/TwoPoleTriangle.lean`). This difference is how the spin of the gluon was seen.

## Physical assumptions
Those of `ThreePartonRate.lean`. The thrust of the partons is taken for that of the hadrons.

## Main results
- `thrust_partons`: `T = max xᵢ`
- `isDecayRate_thrust_iff`: **the distribution of the thrust**
- `isDecayRate_thrust_scalar_iff`: the same for spin zero

## Not covered
Hadronization and higher orders.

## References
- E. Farhi, *Quantum chromodynamics test for jets*, Phys. Rev. Lett. **39**, 1587 (1977)
- A. De Rújula, J. Ellis, E. G. Floratos, M. K. Gaillard, *QCD predictions for hadronic final states
  in e⁺e⁻ annihilation*, Nucl. Phys. B **138**, 387 (1978)
- J. Ellis, I. Karliner, *Measuring the spin of the gluon in e⁺e⁻ annihilation*, Nucl. Phys. B
  **148**, 141 (1979)
- R. Brandelik et al. (TASSO), *Evidence for a spin-1 gluon in three-jet events*, Phys. Lett. B
  **97**, 453 (1980)
- R. K. Ellis, W. J. Stirling, B. R. Webber, *QCD and Collider Physics* (1996)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Jets

open MeasureTheory Set Real PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Partons

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The largest of the three fractions, `x₃ = 2 - x₁ - x₂`. -/
noncomputable def maxFraction (x : ℝ × ℝ) : ℝ := max x.1 (max x.2 (2 - x.1 - x.2))

theorem measurable_maxFraction : Measurable maxFraction := by
  unfold maxFraction
  fun_prop

/-- **The thrust of three massless partons is the largest fraction of the energy.** -/
theorem thrust_partons {p q : Momentum} (hE : 0 < totalEnergy 0 p q) :
    thrust {p, q, -p - q} = maxFraction (energyFractions 0 p q) := by
  have e : totalEnergy 0 p q = ‖p‖ + ‖q‖ + ‖-p - q‖ := by
    simp only [totalEnergy, particleEnergy_massless]
  have h3 : 2 - 2 * ‖p‖ / totalEnergy 0 p q - 2 * ‖q‖ / totalEnergy 0 p q
      = 2 * ‖-p - q‖ / totalEnergy 0 p q := by
    rw [eq_div_iff hE.ne']
    field_simp
    rw [e]
    ring
  have h2 : (0 : ℝ) ≤ 2 / totalEnergy 0 p q := (div_pos two_pos hE).le
  rw [thrust_three (show p + q + (-p - q) = 0 by abel), ← e, maxFraction, energyFractions]
  dsimp only
  rw [h3]
  simp only [mul_div_right_comm (2 : ℝ), mul_max_of_nonneg _ _ h2]

/-- The fractions with `T₁ < max xᵢ ≤ T₂` form the difference of two cut triangles. -/
private theorem partonTriangle_inter_eq {T₁ T₂ : ℝ} (h2 : T₂ < 1) :
    partonTriangle ∩ {x | maxFraction x ∈ Ioc T₁ T₂}
      = cutTriangle (1 - T₂) \ cutTriangle (1 - T₁) := by
  have hcut : ∀ (T : ℝ) (x : ℝ × ℝ), x ∈ cutTriangle (1 - T) ↔ maxFraction x ≤ T := fun T x => by
    rw [maxFraction, max_le_iff, max_le_iff]
    refine and_congr (by rw [sub_sub_cancel]) (and_congr (by rw [sub_sub_cancel]) ?_)
    constructor <;> intro h <;> linarith
  ext x
  simp only [mem_inter_iff, mem_sdiff, hcut]
  change x ∈ partonTriangle ∧ maxFraction x ∈ Ioc T₁ T₂ ↔ _
  rw [mem_Ioc, not_le]
  refine ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨?_, h.2, h.1⟩⟩
  exact cutTriangle_subset_partonTriangle (sub_pos.2 h2).le ((hcut _ _).2 h.1)

/-- The integral of a shape over the fractions with `T₁ < max xᵢ ≤ T₂`, by a primitive in the
cut. -/
private theorem integral_thrust_shape {G : ℝ × ℝ → ℝ} {C D : ℝ → ℝ} {T₁ T₂ : ℝ}
    (h1 : 2 / 3 ≤ T₁) (h12 : T₁ ≤ T₂) (h2 : T₂ < 1)
    (hint : ∀ y, 0 < y → IntegrableOn G (cutTriangle y))
    (hC : ∀ y, 0 < y → y ≤ 1 / 3 → ∫ x in cutTriangle y, G x = C y)
    (hD : ∀ T ∈ Ioo (1 / 2 : ℝ) 1, HasDerivAt (fun T => C (1 - T)) (D T) T)
    (hDc : ContinuousOn D (Ioo (1 / 2) 1)) :
    IntegrableOn G (partonTriangle ∩ {x | maxFraction x ∈ Ioc T₁ T₂}) ∧
      ∫ x in partonTriangle ∩ {x | maxFraction x ∈ Ioc T₁ T₂}, G x = ∫ T in T₁..T₂, D T := by
  rw [partonTriangle_inter_eq h2]
  have hy2 : 0 < 1 - T₂ := sub_pos.2 h2
  have hsub : cutTriangle (1 - T₁) ⊆ cutTriangle (1 - T₂) :=
    cutTriangle_anti (by linarith)
  have hIcc : uIcc T₁ T₂ ⊆ Ioo (1 / 2) 1 := by
    rw [uIcc_of_le h12]
    exact fun T hT => ⟨by linarith [hT.1], by linarith [hT.2]⟩
  refine ⟨(hint _ hy2).mono_set sdiff_subset, ?_⟩
  rw [setIntegral_sdiff (isCompact_cutTriangle _).measurableSet (hint _ hy2) hsub,
    hC _ hy2 (by linarith), hC _ (by linarith) (by linarith),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun T hT => hD T (hIcc hT))
      (hDc.mono hIcc).intervalIntegrable]

private theorem ne_one_of_maxFraction_le {x : ℝ × ℝ} {T : ℝ} (hT : T < 1)
    (h : maxFraction x ≤ T) : x.1 ≠ 1 ∧ x.2 ≠ 1 :=
  ⟨(((le_max_left _ _).trans h).trans_lt hT).ne,
    ((((le_max_left _ _).trans (le_max_right _ _)).trans h).trans_lt hT).ne⟩

/-- The condition on the thrust of the partons is the condition on the fractions. -/
private theorem thrust_mem_iff {T₁ T₂ : ℝ} (h1 : 2 / 3 ≤ T₁) (h2 : T₂ < 1) (p q : Momentum) :
    thrust {p, q, -p - q} ∈ Ioc T₁ T₂
      ↔ energyFractions 0 p q ∈ {x | maxFraction x ∈ Ioc T₁ T₂} := by
  change _ ↔ maxFraction (energyFractions 0 p q) ∈ Ioc T₁ T₂
  have h0 : 0 ≤ totalEnergy 0 p q := add_nonneg (add_nonneg (particleEnergy_nonneg _ _)
    (particleEnergy_nonneg _ _)) (particleEnergy_nonneg _ _)
  rcases h0.lt_or_eq with h | h
  · rw [thrust_partons h]
  -- all momenta vanish: neither side holds
  have h' : ‖p‖ + ‖q‖ + ‖-p - q‖ = 0 := by
    rw [h]
    simp only [totalEnergy, particleEnergy_massless]
  have hp : p = 0 := norm_eq_zero.1 (le_antisymm
    (by linarith [norm_nonneg q, norm_nonneg (-p - q)]) (norm_nonneg _))
  have hq : q = 0 := norm_eq_zero.1 (le_antisymm
    (by linarith [norm_nonneg p, norm_nonneg (-p - q)]) (norm_nonneg _))
  have hT : thrust {p, q, -p - q} = 0 := by
    have e : ∀ m : Momentum, projectedSum {p, q, -p - q} m / momentumSum {p, q, -p - q} = 0 := by
      intro m
      rw [momentumSum_three, h', div_zero]
    obtain ⟨m, -, hm, -⟩ := exists_thrust_axis ({p, q, -p - q} : Multiset Momentum)
    rw [hm, e]
  have hx : maxFraction (energyFractions 0 p q) = 2 := by
    rw [maxFraction, energyFractions, ← h]
    norm_num
  rw [hT, hx]
  constructor
  · intro hc
    linarith [hc.1]
  · intro hc
    linarith [hc.2]

/-- **The distribution of the thrust**: for `2/3 ≤ T₁ ≤ T₂ < 1` the rate to events with
`T₁ < T ≤ T₂` is `Γ₀ (C_F α_s/2π) ∫_{T₁}^{T₂} vectorThrust T dT`. -/
theorem isDecayRate_thrust_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (e g : ℝ)
    {s Γ T₁ T₂ : ℝ} (hs : 0 < s) (h1 : 2 / 3 ≤ T₁) (h12 : T₁ ≤ T₂) (h2 : T₂ < 1)
    {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) :
    IsDecayRate₃ (√s) 0 0 0 (fun p q => if thrust {p, q, -p - q} ∈ Ioc T₁ T₂
        then gluonSquare γ (e * g) 0 u v p q else 0) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (2 * π)
        * ∫ T in T₁..T₂, vectorThrust T) := by
  classical
  obtain ⟨hint, hI⟩ := integral_thrust_shape (G := vectorPoles) h1 h12 h2
    (fun _ => integrableOn_vectorPoles) (fun _ => integral_cutTriangle_vectorPoles)
    (fun _ => hasDerivAt_vectorCut_one_sub) continuousOn_vectorThrust
  simp only [thrust_mem_iff h1 h2]
  rw [isDecayRate_threePartons_iff h hcard e g hs hu hv
    (S := {x | maxFraction x ∈ Ioc T₁ T₂}) (measurable_maxFraction measurableSet_Ioc)
    (fun x hx => ne_one_of_maxFraction_le h2 hx.2) hint, hI]

/-- **The distribution of the thrust for a gluon of spin zero**. -/
theorem isDecayRate_thrust_scalar_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (e g : ℝ) {s Γ T₁ T₂ : ℝ} (hs : 0 < s) (h1 : 2 / 3 ≤ T₁) (h12 : T₁ ≤ T₂) (h2 : T₂ < 1)
    {u v : Momentum → Fin 2 → n → ℂ}
    (hu : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (u p))
    (hv : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (v p)) :
    IsDecayRate₃ (√s) 0 0 0 (fun p q => if thrust {p, q, -p - q} ∈ Ioc T₁ T₂
        then scalarGluonSquare γ (e * g) (fourMomentum 0 p) (fourMomentum 0 q)
          (fourMomentum 0 (-p - q)) (u p) (v q) else 0) Γ
      ↔ Γ = bornRate e s * (colourFactor * (g ^ 2 / (4 * π)) / (4 * π)
        * ∫ T in T₁..T₂, scalarThrust T) := by
  classical
  obtain ⟨hint, hI⟩ := integral_thrust_shape (G := scalarPoles) h1 h12 h2
    (fun _ => integrableOn_scalarPoles) (fun _ => integral_cutTriangle_scalarPoles)
    (fun _ => hasDerivAt_scalarCut_one_sub) continuousOn_scalarThrust
  simp only [thrust_mem_iff h1 h2]
  rw [isDecayRate_scalarGluon_iff h hcard e g hs hu hv
    (S := {x | maxFraction x ∈ Ioc T₁ T₂}) (measurable_maxFraction measurableSet_Ioc)
    (fun x hx => ne_one_of_maxFraction_le h2 hx.2) hint, hI]

end PhysicsMath.ParticlePhysics.Jets
