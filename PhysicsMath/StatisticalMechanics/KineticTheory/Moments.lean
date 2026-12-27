module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic
public import PhysicsMath.StatisticalMechanics.KineticTheory.Maxwellian

/-!
# The fields of a gas as moments of its distribution

`f y v` is the number of particles per volume of space and of velocities at the event `y = (t, x)`
with the velocity `v`. Definitions only; no physical assumption is used. The fields are the fields
of `ContinuumMechanics`; `m` is the mass of a particle and the Boltzmann constant is `1`.

## Main definitions
- `PhaseDensity`
- `numberDensity`, `massDensity`, `meanVelocity`: `n = ∫ f`, `m n`, `u = ∫ v f / n`
- `kineticStress`: `σ_ij = -m ∫ c_i c_j f` with the velocity `c = v - u` about the mean
- `specificEnergy`: the internal energy per mass `e = ∫ |c|² f / (2n)`
- `heatFlux`: `q_i = (m/2) ∫ c_i |c|² f`
- `kineticPressure`: `p = -(tr σ)/3`
- `thermalVariance`: `θ = ∫ |c|² f / (3n)`, the variance of one velocity component
- `localMaxwellian`: the Maxwell distribution with the same `n`, `u` and `θ`

## References
- C. Cercignani, R. Illner, M. Pulvirenti, *The Mathematical Theory of Dilute Gases*,
  chapter "Elementary Properties of the Solutions"
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics

namespace PhysicsMath.StatisticalMechanics.KineticTheory

/-- The density `f(t, x, v)` of particles in space and velocity. -/
abbrev PhaseDensity := Event → Velocity → ℝ

variable (m : ℝ) (f : PhaseDensity)

/-- The number of particles per volume, `n = ∫ f dv`. -/
noncomputable def numberDensity : ScalarField := fun y => ∫ v, f y v

/-- The mass per volume `ρ = m n`. -/
noncomputable def massDensity : ScalarField := fun y => m * numberDensity f y

/-- The mean velocity `u = ∫ v f dv / n`. -/
noncomputable def meanVelocity : VectorField := fun y i => (∫ v, v i * f y v) / numberDensity f y

/-- The stress `σ_ij = -m ∫ (v_i - u_i)(v_j - u_j) f dv`: minus the flux of momentum relative to
the mean motion. -/
noncomputable def kineticStress : TensorField := fun y =>
  Matrix.of fun i j =>
    -(m * ∫ v, (v i - meanVelocity f y i) * (v j - meanVelocity f y j) * f y v)

/-- The internal energy per mass, the kinetic energy of the motion relative to the mean:
`e = ∫ |v - u|² f dv / (2n)`. -/
noncomputable def specificEnergy : ScalarField := fun y =>
  (∫ v, radiusSq (v - meanVelocity f y) * f y v) / (2 * numberDensity f y)

/-- The heat flux `q_i = (m/2) ∫ (v_i - u_i) |v - u|² f dv`. -/
noncomputable def heatFlux : VectorField := fun y i =>
  m / 2 * ∫ v, (v i - meanVelocity f y i) * radiusSq (v - meanVelocity f y) * f y v

/-- The pressure `p = -(tr σ)/3`, the mean normal force per area. -/
noncomputable def kineticPressure : ScalarField := fun y => -(kineticStress m f y).trace / 3

/-- The variance of one velocity component about the mean, `θ = ∫ |v - u|² f dv / (3n)`. The
temperature is `T = m θ`. -/
noncomputable def thermalVariance : ScalarField := fun y =>
  (∫ v, radiusSq (v - meanVelocity f y) * f y v) / (3 * numberDensity f y)

/-- The **local Maxwell distribution** of `f`: the one with the same density, mean velocity and
thermal variance. -/
noncomputable def localMaxwellian : PhaseDensity := fun y =>
  maxwellian (numberDensity f y) (meanVelocity f y) (thermalVariance f y)

end PhysicsMath.StatisticalMechanics.KineticTheory
