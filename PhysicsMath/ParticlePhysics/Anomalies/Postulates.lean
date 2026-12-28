module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic

/-!
# Postulate: gauge invariance survives quantization

A gauge theory with chiral fermions is given classically by a representation `ρ` of the gauge
algebra on the space of all left-handed Weyl fermions (a right-handed fermion is counted as the
left-handed antifermion, in the complex conjugate representation). Quantization can destroy the
gauge symmetry: the theory has a gauge anomaly. The one physical assumption of this topic is that
it does not, in the algebraic form

* `tr ρ(X)³ = 0` for every element `X` of the gauge algebra (gauge anomaly), and
* `tr ρ(X) = 0` for every `X` (mixed anomaly of a gauge field with gravity).

## What is not derived
That these traces are the coefficients of the quantum anomaly (the triangle diagram, or the change
of Fujikawa's path integral measure) is **not** proved here: there is no quantized fermion field in
this library. The two equations are taken as the statement of the assumption. Global anomalies are
not covered.

## Physical assumptions
- Gauge invariance, including in a gravitational background, survives quantization, stated as
  `IsAnomalyFree`.

## Main definitions
- `IsAnomalyFree ρ`: the representation `ρ` on the left-handed fermions has no anomaly

## References
- D. J. Gross, R. Jackiw, *Effect of anomalies on quasi-renormalizable theories*,
  Phys. Rev. D 6, 477 (1972)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, Ch. 19, 20
-/

@[expose] public section

open Matrix

namespace PhysicsMath.ParticlePhysics.Anomalies

variable {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι] [DecidableEq ι]

/-- **Anomaly freedom** of the representation `ρ` of a gauge algebra `V` on the left-handed
fermions. -/
structure IsAnomalyFree (ρ : V →ₗ[ℝ] Matrix ι ι ℂ) : Prop where
  /-- The gauge anomaly vanishes: the trace of the cube of every generator is zero. -/
  cubic : ∀ X, trace (ρ X ^ 3) = 0
  /-- The mixed gauge–gravitational anomaly vanishes: every generator is traceless. -/
  gravitational : ∀ X, trace (ρ X) = 0

end PhysicsMath.ParticlePhysics.Anomalies
