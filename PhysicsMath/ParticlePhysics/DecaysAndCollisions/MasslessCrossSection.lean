module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames

/-!
# Cross sections between particles without mass

For two particles without mass in and out, the golden rule in the centre of momentum frame gives
`σ = ∫_{-1}^{1} g(√s/2, z) dz / (32 π)`, where `g(r, z) = |amp|²/(4 r²)` is the density of states
at the momentum of length `r` under the cosine `z` to a fixed direction.

## Physical assumptions
The golden rule `IsCrossSection`.

## Main results
- `isCrossSection_massless_angle_iff`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Set Filter Metric Real PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

/-- **The cross section of particles without mass** from the density of states as a function of
the length of the momentum and of the angle. -/
theorem isCrossSection_massless_angle_iff {s σ : ℝ} (hs : 0 < s) {u : Momentum} (hu : ‖u‖ = 1)
    {W : Momentum → Momentum → ℝ} {g : ℝ → ℝ → ℝ} (hg : Measurable (Function.uncurry g))
    (hC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C)
    (hd : ∀ p, p ≠ 0 → W p (-p) / (4 * ‖p‖ * ‖p‖) = g ‖p‖ (⟪u, p⟫ / ‖p‖))
    (hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) (√s / 2)) :
    IsCrossSection s 0 0 W σ ↔ σ = (∫ z in (-1 : ℝ)..1, g (√s / 2) z) / (32 * π) := by
  have hE : ∀ p : Momentum, particleEnergy 0 p = ‖p‖ := fun p =>
    shellEnergy_zero_left (norm_nonneg _)
  have hrt : 0 < √s := sqrt_pos.2 hs
  have hstates : ∀ E : ℝ, {p : Momentum | ‖p‖ + ‖p‖ ≤ E} = closedBall 0 (E / 2) := by
    intro E
    ext p
    rw [mem_closedBall_zero_iff, mem_ofPred_eq]
    constructor <;> intro h <;> linarith
  have hrule : IsCrossSection s 0 0 W ((∫ z in (-1 : ℝ)..1, g (√s / 2) z) / (32 * π)) := by
    have h := isGoldenRate_two_body_angle (F := 2 * s) (E₀ := √s) (R := fun E => E / 2)
      (R' := 1 / 2) (total := fun p : Momentum => ‖p‖ + ‖p‖)
      (density := fun p => W p (-p) / (4 * ‖p‖ * ‖p‖)) (g := g) (u := u) hu hg hC hd hG
      ((hasDerivAt_id' _).div_const 2) (div_pos hrt two_pos)
      (Eventually.of_forall hstates) (fun E => ⟨E / 2, (hstates E).subset⟩)
    have hval : (2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
          * (2 * π * ((√s / 2) ^ 2 * (∫ z in (-1 : ℝ)..1, g (√s / 2) z) * (1 / 2)))
        = (∫ z in (-1 : ℝ)..1, g (√s / 2) z) / (32 * π) := by
      have := pi_ne_zero
      have := hs.ne'
      rw [div_pow, sq_sqrt hs.le]
      field_simp
      ring
    rw [hval] at h
    unfold IsCrossSection
    simp only [hE, norm_neg]
    exact h
  exact ⟨fun h => h.hasDerivAt.unique hrule.hasDerivAt, fun h => h ▸ hrule⟩

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
