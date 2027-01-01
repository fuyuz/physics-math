module

public import PhysicsMath.FluidDynamics.SlowFlows.StokesBall
public import PhysicsMath.StatisticalMechanics.BrownianMotion.Diffusion

/-!
# A small ball that sinks, and its diffusion

A ball that moves with the velocity `W` through a fluid at rest sees in its own frame the velocity
`-W` far away, so by Stokes' law the fluid resists with the force `-6πμaW`. A small heavy ball
sinks with the speed at which this balances its weight minus the buoyancy,
`W = (2a²(ρ' - ρ)/9μ) g`, and a small ball in thermal motion diffuses with the coefficient
`T/6πμa` (Einstein, Sutherland).

## Physical assumptions
- Those of `StokesBall.lean`: the flow is the slow flow of Stokes around the ball, and the force is
  the traction on its surface. Using the steady flow for a moving ball is an approximation.
- Weight and buoyancy are `(4πa³/3) (ρ' - ρ) g`, with the densities `ρ'` of the ball and `ρ` of
  the fluid.
- For diffusion: the ball is a Brownian particle of `StatisticalMechanics/BrownianMotion/` (with
  its postulates) whose friction force is the force of the flow.

## Main results
- `ballForce_neg`: the drag `-6πμaW` on a moving ball
- `settling_velocity`
- `diffusionConstant_ball`: `D = T/6πμa`

## References
- G. G. Stokes, *On the Effect of the Internal Friction of Fluids on the Motion of Pendulums*,
  Trans. Camb. Phil. Soc. **9**, part II, 8 (1851)
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in
  ruhenden Flüssigkeiten suspendierten Teilchen*, Ann. Phys. **322**, 549 (1905)
- W. Sutherland, *A dynamical theory of diffusion for non-electrolytes and the molecular mass of
  albumin*, Phil. Mag. **9**, 781 (1905)
-/

@[expose] public section

open Real PhysicsMath.StatisticalMechanics.BrownianMotion

namespace PhysicsMath.FluidDynamics.SlowFlows

variable {a μ : ℝ}

/-- The drag on a ball that moves with the velocity `W` through a fluid at rest. -/
theorem ballForce_neg (ha : 0 < a) (μ : ℝ) (W : Fin 3 → ℝ) :
    ballForce μ a (-W) = -((6 * π * μ * a) • W) := by
  rw [ballForce_eq ha, smul_neg]

/-- **The speed of sinking**: the drag balances weight and buoyancy, with the densities `ρb` of the
ball and `ρf` of the fluid and the acceleration `g` of gravity, exactly if the velocity of the
ball is `(2a²(ρb - ρf)/9μ) g`. -/
theorem settling_velocity (ha : 0 < a) (hμ : μ ≠ 0) (ρb ρf : ℝ) (g W : Fin 3 → ℝ) :
    ballForce μ a (-W) + (4 * π * a ^ 3 / 3 * (ρb - ρf)) • g = 0
      ↔ W = (2 * a ^ 2 * (ρb - ρf) / (9 * μ)) • g := by
  have h6 : 6 * π * μ * a ≠ 0 := by
    have := pi_ne_zero
    positivity
  have e : (4 * π * a ^ 3 / 3 * (ρb - ρf)) • g
      = (6 * π * μ * a) • (2 * a ^ 2 * (ρb - ρf) / (9 * μ)) • g := by
    rw [smul_smul]
    congr 1
    field_simp
    ring
  rw [ballForce_neg ha, neg_add_eq_zero, e]
  exact (smul_right_injective (Fin 3 → ℝ) h6).eq_iff

/-- **Diffusion of a small ball**: a Brownian particle whose friction force is the drag of the
slow flow has the diffusion constant `T/6πμa`. -/
theorem diffusionConstant_ball (ha : 0 < a) {S : Particle}
    (hS : ∀ W : Fin 3 → ℝ, ballForce μ a (-W) = -(S.friction • W)) (T : ℝ) :
    diffusionConstant S T = T / (6 * π * μ * a) := by
  have h := congrFun (hS (fun _ => 1)) 0
  rw [ballForce_neg ha] at h
  simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, mul_one, neg_inj] at h
  rw [diffusionConstant, h]

end PhysicsMath.FluidDynamics.SlowFlows
