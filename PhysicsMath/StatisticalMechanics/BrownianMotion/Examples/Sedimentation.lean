module

public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion
public import PhysicsMath.StatisticalMechanics.BrownianMotion.FokkerPlanck

/-!
# Particles suspended in a liquid (Perrin)

Small heavy particles in a liquid, in the gravitational field: `V(h) = M g h`, where `M` is the mass
of a particle minus the mass of the liquid that it displaces. In equilibrium the concentration
decreases exponentially with the height, as for the atoms of a gas. Perrin measured it and obtained
Boltzmann's constant; it also follows from the diffusion constant and the friction coefficient.

In units with Boltzmann's constant `k`, the temperature in units of energy is `kθ`, where `θ` is
the temperature in kelvin.

## Physical assumptions
The Fokker–Planck equation (`FokkerPlanck.lean`).

## Main results
- `probabilityCurrent_barometric`: the barometric density has no current
- `barometric_ratio`: the ratio of the concentrations at two heights
- `boltzmannConstant_of_ratio`: `k` from the concentrations
- `boltzmannConstant_of_diffusionConstant`: `k = γD/θ`

## References
- J. Perrin, *Mouvement brownien et réalité moléculaire*, Ann. Chim. Phys. **18**, 5 (1909)
-/

@[expose] public section

open Real

namespace PhysicsMath.StatisticalMechanics.BrownianMotion

variable {M g T γ h₁ h₂ : ℝ}

/-- The equilibrium concentration `e^{-Mgh/T}` of particles of buoyant mass `M` at the height
`h`. -/
noncomputable def barometricDensity (M g T h : ℝ) : ℝ :=
  exp (-(M * g * h) / T)

/-- With Einstein's relation, sedimentation and diffusion cancel in the barometric density. -/
theorem probabilityCurrent_barometric (hγ : γ ≠ 0) (hT : T ≠ 0) (h : ℝ) :
    probabilityCurrent γ (T / γ) (fun h => M * g * h) (barometricDensity M g T) h = 0 := by
  have hV : DifferentiableAt ℝ (fun h => M * g * h) h := differentiableAt_id.const_mul _
  have h1 := probabilityCurrent_canonical (γ := γ) (D := T / γ) (T := T) hV 1
  simp only [one_mul] at h1
  have h0 : γ⁻¹ - T / γ / T = 0 := by
    field_simp
    ring
  rw [h0, neg_zero, zero_mul] at h1
  exact h1

/-- The ratio of the concentrations at two heights. -/
theorem barometric_ratio (M g T h₁ h₂ : ℝ) :
    barometricDensity M g T h₁ / barometricDensity M g T h₂
      = exp (M * g * (h₂ - h₁) / T) := by
  rw [barometricDensity, barometricDensity, ← exp_sub]
  congr 1
  ring

/-- **Boltzmann's constant from the height distribution**: from the concentrations at two heights,
the buoyant weight `Mg` and the temperature `θ`. -/
theorem boltzmannConstant_of_ratio {k θ : ℝ} (hk : k ≠ 0) (hθ : θ ≠ 0) (hMg : M * g ≠ 0)
    (hh : h₁ ≠ h₂) :
    k = M * g * (h₂ - h₁)
      / (θ * log (barometricDensity M g (k * θ) h₁ / barometricDensity M g (k * θ) h₂)) := by
  have h0 : h₂ - h₁ ≠ 0 := sub_ne_zero.2 hh.symm
  obtain ⟨hM, hg⟩ := mul_ne_zero_iff.1 hMg
  rw [barometric_ratio, log_exp]
  field_simp

/-- **Boltzmann's constant from diffusion**: `k = γD/θ`, where `D` is the diffusion constant of a
particle with friction coefficient `γ` at the temperature `θ`. This is the definition
`D = T/γ` solved for `k`, with `T = kθ`. That `D` is the rate at which the mean square displacement
grows is `tendsto_meanSquareDisplacement_long` (`BrownianMotion/Diffusion.lean`). -/
theorem boltzmannConstant_of_diffusionConstant (S : Particle) {k θ : ℝ} (hθ : θ ≠ 0) :
    k = S.friction * diffusionConstant S (k * θ) / θ := by
  have := S.friction_pos.ne'
  rw [diffusionConstant]
  field_simp

end PhysicsMath.StatisticalMechanics.BrownianMotion
