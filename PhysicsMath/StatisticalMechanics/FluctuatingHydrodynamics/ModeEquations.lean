module

public import PhysicsMath.Mathematics.LorentzianFourier
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion

/-!
# The noise of a hydrodynamic mode

In linearized hydrodynamics every Fourier mode `a` of a field that diffuses or is damped obeys
`da = -γ a dt + noise`, with the rate `γ = D k²`. The noise is fixed by the variance `S` that the
mode has in equilibrium: this is the fluctuation–dissipation theorem. Each real component of a
complex mode obeys Langevin's equation, with `a` in the place of the velocity of a particle of
mass `1` and friction `γ`, so the results of `BrownianMotion/` apply: the noise of the integrated
strength `σ` keeps the Gaussian distribution of variance `S` iff `σ² = 2γS`, and then
`⟨a(0) a(t)⟩ = S e^{-γ t}`. The light scattered by a density fluctuation is a Lorentz line of half
width `γ` around the frequency of the incident light.

## Physical assumptions
Linearized hydrodynamics with a random stress (Landau and Lifshitz): every mode obeys Langevin's
equation, independently of the equations of motion of the molecules. The variance `S` of a mode in
equilibrium is an input, taken from statistical mechanics.

## Main definitions
- `noisyMode`: the Langevin equation of a mode with the rate `γ` and the variance `S`

## Main results
- `noisyMode_stationary_iff`: **the noise that fits the friction**
- `integral_noisyMode_mul_noisyMode`: `⟨a(0) a(t)⟩ = S e^{-γ t}`
- `integral_spectrum`: **the Lorentz line**,
  `∫ S e^{-γ|t|} cos ωt dt = 2π S (γ/π)/(ω² + γ²)`

## Not covered
The three lines of Rayleigh and Brillouin of a fluid that conducts sound, and the ratio of Landau
and Placzek.

## References
- E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2, §88–89
- R. Kubo, *The fluctuation-dissipation theorem*, Rep. Prog. Phys. **29**, 255 (1966)
-/

@[expose] public section

open Real MeasureTheory ProbabilityTheory PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.BrownianMotion

namespace PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics

variable {γ S t : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- The Langevin equation of one real mode with the decay rate `γ`, driven by the noise that gives
it the variance `S`: mass `1`, friction `γ`, noise strength `√(2γS)`. -/
noncomputable def noisyMode (γ S : ℝ) (hγ : 0 < γ) : Particle where
  mass := 1
  friction := γ
  noise := √(2 * γ * S)
  mass_pos := one_pos
  friction_pos := hγ

theorem noisyMode_noise_sq (hγ : 0 < γ) (hS : 0 ≤ S) :
    (noisyMode γ S hγ).noise ^ 2 = 2 * γ * S := by
  simp only [noisyMode]
  exact sq_sqrt (by positivity)

theorem noisyMode_rate (hγ : 0 < γ) : (noisyMode γ S hγ).rate = γ := by
  simp only [Particle.rate, noisyMode, div_one]

/-- **The noise that fits the friction**: a mode with the decay rate `γ` keeps the Gaussian
distribution of variance `S` iff the strength `σ` of its noise has `σ² = 2γS`. -/
theorem noisyMode_stationary_iff (E : Ensemble P) (M : Particle) (hM : M.mass = 1) (hS : 0 ≤ S)
    (h₀ : HasLaw E.initialVelocity (maxwell S 1) P) :
    (∀ t, 0 ≤ t → HasLaw (E.velocity M 0 t) (maxwell S 1) P)
      ↔ M.noise ^ 2 = 2 * M.friction * S := by
  rw [← hM] at h₀ ⊢
  exact E.maxwell_stationary_iff M hS h₀

/-- **The correlation of a mode at two times** is `⟨a(0) a(t)⟩ = S e^{-γ t}`. -/
theorem integral_noisyMode_mul_noisyMode (E : Ensemble P) (hγ : 0 < γ) (hS : 0 ≤ S)
    (h₀ : HasLaw E.initialVelocity (maxwell S 1) P) (ht : 0 ≤ t) :
    ∫ ω, E.velocity (noisyMode γ S hγ) 0 0 ω * E.velocity (noisyMode γ S hγ) 0 t ω ∂P
      = S * exp (-γ * t) := by
  rw [E.integral_velocity_mul_velocity (noisyMode γ S hγ) hS h₀ ht, velocityCorrelation,
    noisyMode_rate]
  simp only [noisyMode, div_one]

/-- **The Lorentz line**: the spectrum of a stationary mode with `⟨a(0) a(t)⟩ = S e^{-γ|t|}` is a
Lorentzian of half width `γ`. -/
theorem integral_spectrum (hγ : 0 < γ) (ω : ℝ) :
    ∫ t, S * exp (-(γ * |t|)) * cos (ω * t) = 2 * π * S * lorentzian γ ω := by
  simp_rw [mul_assoc S]
  rw [integral_const_mul, integral_exp_neg_mul_abs_mul_cos hγ, lorentzian]
  have := pi_ne_zero
  rw [add_comm (γ ^ 2)]
  field_simp

end PhysicsMath.StatisticalMechanics.FluctuatingHydrodynamics
