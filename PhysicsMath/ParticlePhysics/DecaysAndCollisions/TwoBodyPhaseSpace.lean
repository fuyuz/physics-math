module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.GoldenRuleFrames

/-!
# Cross sections with massive particles in the final state

The golden rule in the centre of momentum frame for a density of states that depends on the
length of the final momentum and on its cosine `z` to a fixed direction, for the two common pairs
of final masses: two particles of the same mass `μ`, with momentum `q = √(s/4 - μ²)`, and a
particle without mass with one of mass `m`, with momentum `q = (s - m²)/(2√s)`. In both cases the
cross section is an integral over `z` at the length `q`. The case without any mass is
`isCrossSection_massless_angle_iff`.

## Physical assumptions
The golden rule `IsCrossSection`, `IsCrossSectionCM`.

## Main results
- `isCrossSection_equalMass_angle_iff`
- `isCrossSectionCM_massless_massive_angle_iff`

## References
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §4.5
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.DecaysAndCollisions

open MeasureTheory Set Filter Metric Real PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

/-- **Two final particles of the same mass** `μ`: the states below the energy `E` form the ball of
radius `√(E²/4 - μ²)`, and the cross section follows from the density of states at the momentum
`q = √(s/4 - μ²)`. -/
theorem isCrossSection_equalMass_angle_iff {s μ σ : ℝ} (hμ : 0 ≤ μ) (hs : 4 * μ ^ 2 < s)
    {u : Momentum} (hu : ‖u‖ = 1) {W : Momentum → Momentum → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C)
    (hd : ∀ p, p ≠ 0 → W p (-p) / (4 * particleEnergy μ p * particleEnergy μ (-p))
      = g ‖p‖ (⟪u, p⟫ / ‖p‖))
    (hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) √(s / 4 - μ ^ 2)) :
    IsCrossSection s μ μ W σ
      ↔ σ = (2 * s)⁻¹ * ((2 * π) ^ 2)⁻¹
        * (2 * π * (√(s / 4 - μ ^ 2) ^ 2
          * (∫ z in (-1 : ℝ)..1, g √(s / 4 - μ ^ 2) z) * (√s / (4 * √(s / 4 - μ ^ 2))))) := by
  have hs0 : 0 < s := (mul_nonneg (by norm_num) (sq_nonneg μ)).trans_lt hs
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hμs : 2 * μ < √s := by
    refine (pow_lt_pow_iff_left₀ (mul_nonneg zero_le_two hμ) hrt.le two_ne_zero).1 ?_
    rw [sq_sqrt hs0.le, mul_pow]
    linarith
  set R : ℝ → ℝ := fun E => √(E ^ 2 / 4 - μ ^ 2) with hR
  have hRs : R √s = √(s / 4 - μ ^ 2) := by simp only [hR, sq_sqrt hs0.le]
  have hstates : ∀ᶠ E in 𝓝 (√s),
      {p : Momentum | particleEnergy μ p + particleEnergy μ (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hμs] with E hE
    have hE0 : 0 < E := (mul_nonneg zero_le_two hμ).trans_lt hE
    have hE2 : 0 ≤ E ^ 2 / 4 - μ ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg zero_le_two hμ) hE.le 2
      rw [mul_pow] at this
      linarith
    ext p
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, particleEnergy_neg, ← two_mul,
      ← le_div_iff₀' two_pos, particleEnergy, shellEnergy, sqrt_le_iff, hR]
    simp only
    rw [le_sqrt (norm_nonneg _) hE2, div_pow, le_sub_iff_add_le]
    norm_num
    exact fun _ => (half_pos hE0).le
  have hR2 : 0 < (√s) ^ 2 / 4 - μ ^ 2 := by
    rw [sq_sqrt hs0.le]
    linarith
  have hR0 : 0 < R √s := sqrt_pos.2 hR2
  have hderiv : HasDerivAt R (√s / (4 * R √s)) √s := by
    have h1 := (((hasDerivAt_pow 2 (√s)).div_const 4).sub_const (μ ^ 2)).sqrt hR2.ne'
    refine h1.congr_deriv ?_
    simp only [hR, Nat.cast_ofNat]
    rw [show 2 - 1 = 1 from rfl, pow_one]
    have := (sqrt_pos.2 hR2).ne'
    field_simp
  rw [← hRs] at hG ⊢
  refine IsGoldenRate.iff_eq ?_
  exact isGoldenRate_two_body_angle (F := 2 * s) (E₀ := √s)
    (total := fun p : Momentum => particleEnergy μ p + particleEnergy μ (-p))
    (density := fun p => W p (-p) / (4 * particleEnergy μ p * particleEnergy μ (-p)))
    (g := g) hu hg hC hd hG hderiv hR0 hstates fun E => ⟨E, fun p hp => by
      rw [mem_closedBall_zero_iff]
      exact (le_add_of_le_of_nonneg (norm_le_particleEnergy μ p)
        (particleEnergy_nonneg μ (-p))).trans hp⟩

/-- **One final particle without mass and one of mass** `m`, after incoming particles of the
masses `mₐ`, `m_b`: the cross section follows from the density of states at the momentum
`q = (s - m²)/(2√s)`; the factor `(s + m²)/(2s)` is the derivative of `q` in the total energy. -/
theorem isCrossSectionCM_massless_massive_angle_iff {s mₐ m_b m σ : ℝ} (hs : m ^ 2 < s)
    {u : Momentum} (hu : ‖u‖ = 1) {W : Momentum → Momentum → ℝ} {g : ℝ → ℝ → ℝ}
    (hg : Measurable (Function.uncurry g))
    (hC : ∀ ρ, ∃ C, ∀ r z, 0 < r → r ≤ ρ → z ∈ Icc (-1 : ℝ) 1 → r ^ 2 * |g r z| ≤ C)
    (hd : ∀ p, p ≠ 0 → W p (-p) / (4 * particleEnergy 0 p * particleEnergy m (-p))
      = g ‖p‖ (⟪u, p⟫ / ‖p‖))
    (hG : ContinuousAt (fun r => r ^ 2 * ∫ z in (-1 : ℝ)..1, g r z) ((s - m ^ 2) / (2 * √s))) :
    IsCrossSectionCM s mₐ m_b 0 m W σ
      ↔ σ = (4 * √(((s - mₐ ^ 2 - m_b ^ 2) / 2) ^ 2 - mₐ ^ 2 * m_b ^ 2))⁻¹ * ((2 * π) ^ 2)⁻¹
        * (2 * π * (((s - m ^ 2) / (2 * √s)) ^ 2
          * (∫ z in (-1 : ℝ)..1, g ((s - m ^ 2) / (2 * √s)) z) * ((s + m ^ 2) / (2 * s)))) := by
  have hs0 : 0 < s := (sq_nonneg m).trans_lt hs
  have hrt : 0 < √s := sqrt_pos.2 hs0
  have hsq : (√s) ^ 2 = s := sq_sqrt hs0.le
  set R : ℝ → ℝ := fun E => (E ^ 2 - m ^ 2) / (2 * E) with hR
  have hRs : R √s = (s - m ^ 2) / (2 * √s) := by simp only [hR, hsq]
  have hderiv : HasDerivAt R ((s + m ^ 2) / (2 * s)) √s := by
    have h := hasDerivAt_massless_add_massive_radius m hrt.ne'
    rwa [hsq] at h
  have hstates : ∀ᶠ E in 𝓝 (√s),
      {p : Momentum | particleEnergy 0 p + particleEnergy m (-p) ≤ E} = closedBall 0 (R E) := by
    filter_upwards [eventually_gt_nhds hrt] with E hE
    exact setOf_massless_add_massive_le m hE
  have hR0 : 0 < R √s := hRs ▸ div_pos (sub_pos.2 hs) (mul_pos two_pos hrt)
  rw [← hRs] at hG ⊢
  refine IsGoldenRate.iff_eq ?_
  exact isGoldenRate_two_body_angle
    (F := 4 * √(((s - mₐ ^ 2 - m_b ^ 2) / 2) ^ 2 - mₐ ^ 2 * m_b ^ 2)) (E₀ := √s)
    (total := fun p : Momentum => particleEnergy 0 p + particleEnergy m (-p))
    (density := fun p => W p (-p) / (4 * particleEnergy 0 p * particleEnergy m (-p)))
    (g := g) hu hg hC hd hG hderiv hR0 hstates fun E => ⟨E, fun p hp => by
      rw [mem_closedBall_zero_iff]
      exact (le_add_of_le_of_nonneg (norm_le_particleEnergy _ _)
        (particleEnergy_nonneg _ _)).trans hp⟩

end PhysicsMath.ParticlePhysics.DecaysAndCollisions
