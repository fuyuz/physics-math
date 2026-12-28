module

public import PhysicsMath.ParticlePhysics.Unification.BetaCoefficients
public import PhysicsMath.ParticlePhysics.Unification.RunningCoupling

/-!
# A test of the unification of the couplings

If the three couplings of the Standard Model come from one coupling of a unified group, they agree
at one scale, with the normalization of the hypercharge of `SU(5)`. At one loop this fixes a ratio
of their differences at every scale,
`(1/α₂ - 1/α₃)/(1/α₁ - 1/α₂) = (b₂ - b₃)/(b₁ - b₂)`.

For the coefficients `41/10, -19/6, -7` of the Standard Model the right side is `115/218 ≈ 0.53`.
For the coefficients `33/5, 1, -3` of its supersymmetric extension it is `5/7 ≈ 0.71`. The
measured values at the mass of the Z boson, `1/α ≈ 59.0, 29.6, 8.5`, give `≈ 0.72` for the left
side: these are data, not a theorem.

## Physical assumptions
The equation of the running coupling at one loop (`RunningCoupling.lean`), and that the three
couplings agree at one scale: the hypothesis of unification.

## Main results
- `unification_ratio`: the ratio of the differences
- `standardModel_ratio`: `(b₂ - b₃)/(b₁ - b₂) = 115/218`, from the indices of the fields
- `standardModel_coupling_ratio`, `supersymmetric_coupling_ratio`: `115/218` and `5/7`

## Not covered
The beta function itself (in particular the coefficients of the supersymmetric extension are only
quoted), two loops and thresholds, and the decay of the proton.

## References
- H. Georgi, H. R. Quinn, S. Weinberg, *Hierarchy of interactions in unified gauge theories*,
  Phys. Rev. Lett. 33, 451 (1974)
- S. Dimopoulos, S. Raby, F. Wilczek, *Supersymmetry and the scale of unification*,
  Phys. Rev. D 24, 1681 (1981)
-/

@[expose] public section

open Real Set

namespace PhysicsMath.ParticlePhysics.Unification

/-- **Unification fixes a ratio of the couplings at every scale**: if three couplings with the
coefficients `b₁, b₂, b₃` agree at the scale `M`, then at every scale at which `α₁ ≠ α₂`,
`(1/α₂ - 1/α₃)/(1/α₁ - 1/α₂) = (b₂ - b₃)/(b₁ - b₂)`. -/
theorem unification_ratio {b₁ b₂ b₃ : ℝ} {g₁ g₂ g₃ : ℝ → ℝ} {s : Set ℝ} {M μ : ℝ}
    (h₁ : IsOneLoopRunning b₁ g₁ s) (h₂ : IsOneLoopRunning b₂ g₂ s)
    (h₃ : IsOneLoopRunning b₃ g₃ s) (hs : IsOpen s) (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0)
    (hM : M ∈ s) (hμ : μ ∈ s) (hg : g₁ M ≠ 0) (h12 : alpha (g₁ M) = alpha (g₂ M))
    (h13 : alpha (g₁ M) = alpha (g₃ M)) (hne : alpha (g₁ μ) ≠ alpha (g₂ μ)) :
    ((alpha (g₂ μ))⁻¹ - (alpha (g₃ μ))⁻¹) / ((alpha (g₁ μ))⁻¹ - (alpha (g₂ μ))⁻¹)
      = (b₂ - b₃) / (b₁ - b₂) := by
  have hg2 : g₂ M ≠ 0 := fun h => (alpha_pos hg).ne' (by rw [h12, h, alpha, zero_pow two_ne_zero,
    zero_div])
  have hg3 : g₃ M ≠ 0 := fun h => (alpha_pos hg).ne' (by rw [h13, h, alpha, zero_pow two_ne_zero,
    zero_div])
  have e₁ := h₁.inv_alpha hs hconv hpos hM hμ hg
  have e₂ := h₂.inv_alpha hs hconv hpos hM hμ hg2
  have e₃ := h₃.inv_alpha hs hconv hpos hM hμ hg3
  rw [← h12] at e₂
  rw [← h13] at e₃
  have d12 : (alpha (g₁ μ))⁻¹ - (alpha (g₂ μ))⁻¹ = -((b₁ - b₂) / (2 * π) * log (μ / M)) := by
    rw [e₁, e₂]
    ring
  have d23 : (alpha (g₂ μ))⁻¹ - (alpha (g₃ μ))⁻¹ = -((b₂ - b₃) / (2 * π) * log (μ / M)) := by
    rw [e₂, e₃]
    ring
  have hlog : log (μ / M) ≠ 0 := fun h => by
    rw [h, mul_zero, neg_zero, sub_eq_zero, inv_inj] at d12
    exact hne d12
  have hπ := pi_pos.ne'
  have hb : b₁ - b₂ ≠ 0 := fun h => by
    rw [h, zero_div, zero_mul, neg_zero, sub_eq_zero, inv_inj] at d12
    exact hne d12
  rw [d12, d23]
  field_simp

/-- **The Standard Model**: the ratio is `115/218`. -/
theorem standardModel_ratio :
    let b₃ := runningCoefficient 3 (3 * 2) 0
    let b₂ := runningCoefficient 2 (3 * ((3 + 1) / 2)) (1 / 2)
    let b₁ := runningCoefficient 0
      (3 * (3 / 5 * hyperchargeSquareSum (Anomalies.smRep 3 standardHypercharges)))
      (3 / 5 * hyperchargeSquareSum (Anomalies.doubletRep 3 (1 / 2)))
    (b₂ - b₃) / (b₁ - b₂) = 115 / 218 := by
  intro b₃ b₂ b₁
  obtain ⟨h3, h2, h1⟩ := standardModel_coefficients
  simp only [b₁, b₂, b₃, h1, h2, h3]
  norm_num

/-- **The couplings of the Standard Model**, if unified, obey
`(1/α₂ - 1/α₃)/(1/α₁ - 1/α₂) = 115/218` at every scale. -/
theorem standardModel_coupling_ratio {g₁ g₂ g₃ : ℝ → ℝ} {s : Set ℝ} {M μ : ℝ}
    (h₁ : IsOneLoopRunning (41 / 10) g₁ s) (h₂ : IsOneLoopRunning (-(19 / 6)) g₂ s)
    (h₃ : IsOneLoopRunning (-7) g₃ s) (hs : IsOpen s) (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0)
    (hM : M ∈ s) (hμ : μ ∈ s) (hg : g₁ M ≠ 0) (h12 : alpha (g₁ M) = alpha (g₂ M))
    (h13 : alpha (g₁ M) = alpha (g₃ M)) (hne : alpha (g₁ μ) ≠ alpha (g₂ μ)) :
    ((alpha (g₂ μ))⁻¹ - (alpha (g₃ μ))⁻¹) / ((alpha (g₁ μ))⁻¹ - (alpha (g₂ μ))⁻¹)
      = 115 / 218 := by
  rw [unification_ratio h₁ h₂ h₃ hs hconv hpos hM hμ hg h12 h13 hne]
  norm_num

/-- With the coefficients `33/5, 1, -3` of the supersymmetric extension the ratio is `5/7`. -/
theorem supersymmetric_coupling_ratio {g₁ g₂ g₃ : ℝ → ℝ} {s : Set ℝ} {M μ : ℝ}
    (h₁ : IsOneLoopRunning (33 / 5) g₁ s) (h₂ : IsOneLoopRunning 1 g₂ s)
    (h₃ : IsOneLoopRunning (-3) g₃ s) (hs : IsOpen s) (hconv : Convex ℝ s) (hpos : s ⊆ Ioi 0)
    (hM : M ∈ s) (hμ : μ ∈ s) (hg : g₁ M ≠ 0) (h12 : alpha (g₁ M) = alpha (g₂ M))
    (h13 : alpha (g₁ M) = alpha (g₃ M)) (hne : alpha (g₁ μ) ≠ alpha (g₂ μ)) :
    ((alpha (g₂ μ))⁻¹ - (alpha (g₃ μ))⁻¹) / ((alpha (g₁ μ))⁻¹ - (alpha (g₂ μ))⁻¹)
      = 5 / 7 := by
  rw [unification_ratio h₁ h₂ h₃ hs hconv hpos hM hμ hg h12 h13 hne]
  norm_num

end PhysicsMath.ParticlePhysics.Unification
