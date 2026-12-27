module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import PhysicsMath.ContinuumMechanics.FromParticles.Basic

/-!
# The motion of the particles

The starting point is Newton's mechanics of finitely many particles. Nothing about continua is
assumed.

## Physical assumptions
- **Newton's second law** `m_k x_k'' = ∑_l F_kl + m_k b(t, x_k)` and **third law**
  `F_kl = -F_lk` (`IsParticleMotion`). These are the laws of `ClassicalMechanics/Newtonian/`, for
  several particles; `b` is an external force per mass, an input.
- **Central forces** (`IsCentral`): `F_kl` is parallel to `x_k - x_l`. Used only for the symmetry of
  the stress.
- **Pair potentials** (`IsPairPotential`): `F_kl = -∇V_kl(x_k - x_l)`. Used only for the balance of
  energy.

The masses are positive. The trajectories are `C²`, the forces along them `C¹` in time, and `b` is
continuous; these are regularity assumptions.

## Not covered
- Quantum mechanics, forces between three or more particles, forces that depend on velocities,
  collisions with jumps of the velocity (hard spheres).
-/

@[expose] public section

open PhysicsMath.Mathematics

namespace PhysicsMath.ContinuumMechanics.FromParticles

variable {ι : Type*} [Fintype ι]

/-- **Newton's laws** for the trajectories `X k` of particles with masses `m k`, with the force
`F k l` on the particle `k` from the particle `l`, and the external force `b` per mass. -/
structure IsParticleMotion (m : ι → ℝ) (X : ι → ℝ → Fin 3 → ℝ) (F : ι → ι → ℝ → Fin 3 → ℝ)
    (b : VectorField) : Prop where
  mass_pos : ∀ k, 0 < m k
  contDiff_position : ∀ k, ContDiff ℝ 2 (X k)
  contDiff_force : ∀ k l, ContDiff ℝ 1 (F k l)
  continuous_bodyForce : Continuous b
  /-- Newton's third law. -/
  third_law : ∀ k l t, F k l t = -F l k t
  /-- Newton's second law. -/
  second_law : ∀ k t,
    m k • deriv (deriv (X k)) t = (∑ l, F k l t) + m k • b (event t (X k t))

/-- **Central forces**: the force between two particles is parallel to the line that joins them. -/
def IsCentral (X : ι → ℝ → Fin 3 → ℝ) (F : ι → ι → ℝ → Fin 3 → ℝ) : Prop :=
  ∀ k l t, ∃ c : ℝ, F k l t = c • (X k t - X l t)

/-- **Pair potentials**: the force on `k` from `l` is `-∇V_kl (x_k - x_l)`, and both particles see
the same potential. The terms `V k k` only add a constant to the energy; they may be chosen zero. -/
structure IsPairPotential (X : ι → ℝ → Fin 3 → ℝ) (F : ι → ι → ℝ → Fin 3 → ℝ)
    (V : ι → ι → (Fin 3 → ℝ) → ℝ) : Prop where
  contDiff : ∀ k l, ContDiff ℝ 2 (V k l)
  symm : ∀ k l r, V l k (-r) = V k l r
  /-- The force is minus the gradient of the potential. -/
  force_eq : ∀ k l t i, F k l t i = -partialDeriv i (V k l) (X k t - X l t)

end PhysicsMath.ContinuumMechanics.FromParticles
