module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import PhysicsMath.Mathematics.AngularBallIntegrals
public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.Kinematics

/-!
# The general forms of the golden rule, and the distribution of the angle

The rule for incoming particles with masses reduces to the one for massless particles, and the
rule for a moving particle to the one for a particle at rest. For two particles in the final state
whose squared amplitude depends on the angle `θ` with an axis, the rate is the integral over
`cos θ` of the density on the energy shell.

## Physical assumptions
The golden rule (`Postulates.lean`).

## Main results
- `isCrossSectionCM_massless_iff`: without incoming masses, `IsCrossSection`
- `isMovingDecayRate₂_zero_iff`: at rest, `IsDecayRate₂`
- `isGoldenRate_two_body_angle`: the rule for two particles with an angular distribution

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Filter Set Metric Real PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

/-- **Without incoming masses** the cross section in the centre of momentum frame is the cross
section of two massless particles: the flux factor `4 a·b` is `2s`. -/
theorem isCrossSectionCM_massless_iff {s m₁ m₂ σ : ℝ} (hs : 0 ≤ s)
    {W : Momentum → Momentum → ℝ} :
    IsCrossSectionCM s 0 0 m₁ m₂ W σ ↔ IsCrossSection s m₁ m₂ W σ := by
  have h : 4 * √(((s - 0 ^ 2 - 0 ^ 2) / 2) ^ 2 - 0 ^ 2 * 0 ^ 2) = 2 * s := by
    have h1 : ((s - 0 ^ 2 - 0 ^ 2) / 2) ^ 2 - 0 ^ 2 * 0 ^ 2 = (s / 2) ^ 2 := by ring
    rw [h1, sqrt_sq (div_nonneg hs zero_le_two)]
    ring
  rw [IsCrossSectionCM, IsCrossSection, h]

/-- **A particle at rest**: the rule for a moving particle with `P = 0` is the rule for the decay
at rest. -/
theorem isMovingDecayRate₂_zero_iff {M m₁ m₂ Γ : ℝ} (hM : 0 ≤ M)
    {W : Momentum → Momentum → ℝ} :
    IsMovingDecayRate₂ M m₁ m₂ 0 W Γ ↔ IsDecayRate₂ M m₁ m₂ W Γ := by
  have h : particleEnergy M 0 = M := by
    rw [particleEnergy, norm_zero, shellEnergy, zero_pow two_ne_zero, zero_add, sqrt_sq hM]
  simp only [IsMovingDecayRate₂, IsDecayRate₂, h, zero_sub]

/-- **Two particles with an angular distribution**: let the density of states be
`g(|p|, cos θ)`, where `θ` is the angle between `p` and the unit vector `u`, with `r² |g|`
bounded for bounded `r`, and let the states of total energy at most `E` form the ball of radius
`R E`. Then the rate is `2π R² R' ∫_{-1}^{1} g(R, z) dz / (F (2π)²)`. -/
theorem isGoldenRate_two_body_angle {F E₀ R' : ℝ} {total density : Momentum → ℝ}
    {g : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {u : Momentum} (hu : ‖u‖ = 1)
    (hg : Measurable (Function.uncurry g))
    (hC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C)
    (hd : ∀ p, p ≠ 0 → density p = g ‖p‖ (⟪u, p⟫ / ‖p‖))
    (hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) (R E₀))
    (hR : HasDerivAt R R' E₀) (hR0 : 0 < R E₀)
    (hstates : ∀ᶠ E in 𝓝 E₀, {p | total p ≤ E} = closedBall 0 (R E))
    (hball : ∀ E, ∃ r, {p | total p ≤ E} ⊆ closedBall 0 r) :
    IsGoldenRate 2 F E₀ total density
      (F⁻¹ * ((2 * π) ^ 2)⁻¹
        * (2 * π * (R E₀ ^ 2 * (∫ z in (-1 : ℝ)..1, g (R E₀) z) * R'))) := by
  have hae : ∀ᵐ p : Momentum, density p = g ‖p‖ (⟪u, p⟫ / ‖p‖) := by
    filter_upwards [Measure.ae_ne volume (0 : Momentum)] with p hp
    exact hd p hp
  set G : ℝ → ℝ := fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z with hGdef
  have hball' : ∀ r, 0 ≤ r → IntegrableOn density (closedBall 0 r) ∧
      IntervalIntegrable G volume 0 r ∧
      ∫ p in closedBall (0 : Momentum) r, density p = 2 * π * ∫ t in (0 : ℝ)..r, G t := by
    intro r hr
    obtain ⟨C, hC'⟩ := hC r
    set g' : ℝ → ℝ → ℝ := fun t z => if t ≤ r then g t z else 0 with hg'
    have hg'm : Measurable (Function.uncurry g') :=
      Measurable.ite (measurableSet_le measurable_fst measurable_const) hg measurable_const
    have hb : ∀ t z, 0 < t → z ∈ Icc (-1 : ℝ) 1 → t ^ 2 * |g' t z| ≤ max C 0 := by
      intro t z ht hz
      simp only [hg']
      split_ifs with htr
      · exact (hC' t z ht htr hz).trans (le_max_left _ _)
      · rw [abs_zero, mul_zero]
        exact le_max_right _ _
    have h := closedBall_angle hg'm hu hr hb
    have hin : ∀ᵐ p ∂volume.restrict (closedBall (0 : Momentum) r),
        g' ‖p‖ (⟪u, p⟫ / ‖p‖) = density p := by
      filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem measurableSet_closedBall] with p hp hpr
      rw [hp, hg']
      exact ite_eq_left (mem_closedBall_zero_iff.1 hpr)
    have hGG : EqOn (fun t => t ^ 2 * ∫ z in (-1 : ℝ)..1, g' t z) G (uIcc 0 r) := by
      intro t ht
      rw [uIcc_of_le hr] at ht
      simp only [hGdef, hg', ite_eq_left ht.2]
    refine ⟨h.1.congr_fun_ae hin, h.2.1.congr (hGG.mono uIoc_subset_uIcc), ?_⟩
    rw [← integral_congr_ae hin, h.2.2, intervalIntegral.integral_congr hGG]
  refine ⟨fun E => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := hball E
    exact (hball' (max r 0) (le_max_right _ _)).1.mono_set
      (hr.trans (closedBall_subset_closedBall (le_max_left _ _)))
  rw [show 3 * 2 - 4 = 2 from rfl]
  have hGm : StronglyMeasurable G := by
    have h1 : Measurable fun r => ∫ z in Ioc (-1 : ℝ) 1, g r z :=
      (StronglyMeasurable.integral_prod_right' hg.stronglyMeasurable).measurable
    have h2 : G = fun r => r ^ 2 * ∫ z in Ioc (-1 : ℝ) 1, g r z := by
      funext r
      rw [hGdef]
      simp only [intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num)]
    rw [h2]
    exact ((measurable_id.pow_const 2).mul h1).stronglyMeasurable
  have hprim : HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, G t) (G (R E₀)) (R E₀) :=
    intervalIntegral.integral_hasDerivAt_right (hball' _ hR0.le).2.1
      hGm.stronglyMeasurableAtFilter hG
  have h := ((hprim.comp E₀ hR).const_mul (2 * π)).const_mul (F⁻¹ * ((2 * π) ^ 2)⁻¹)
  refine h.congr_of_eventuallyEq ?_
  have hpos : ∀ᶠ E in 𝓝 E₀, 0 < R E := hR.continuousAt.eventually_const_lt hR0
  filter_upwards [hstates, hpos] with E h1 h2
  rw [h1, (hball' _ h2.le).2.2]
  rfl

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
