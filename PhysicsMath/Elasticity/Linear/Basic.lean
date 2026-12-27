module

public import PhysicsMath.ContinuumMechanics.Foundations.Basic

/-!
# Linear elasticity: displacement, strain and Lagrangian density

Definitions only; nothing is assumed about nature here.

A deformation moves the matter at the position `x` to `x + u(t, x)`, where `u` is the displacement.
In the linear theory the gradient of `u` is small, and positions in the deformed and in the
undeformed body are **not distinguished**: fields are functions of the time and of one position, and
all derivatives are taken with respect to it. The body fills all of space; boundaries are **not
covered**.

## Main definitions
- `strain G`: the strain `ε = (G + Gᵀ) / 2` of a displacement gradient `G`
- `hookeEnergy lam mu G`: the density `lam/2 (tr ε)² + mu tr (ε²)`
- `stress lam mu u`: the stress of Hooke's law, `isotropicStress lam mu (∇u)`
- `velocity u`: `∂_t u`
- `laplacian f`, `curl u`: the spatial Laplacian and curl
- `lagrangianDensity ρ W b u`: `½ ρ |∂_t u|² - W (∇u) + ρ b · u`

## References
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §1, §4, §22
-/

@[expose] public section

open PhysicsMath.Mathematics PhysicsMath.ContinuumMechanics
open scoped Matrix

namespace PhysicsMath.Elasticity.Linear

/-- The **strain** `ε = (G + Gᵀ) / 2`, the symmetric part of the displacement gradient `G`. -/
noncomputable def strain (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 2 : ℝ) • (G + Gᵀ)

/-- The elastic energy per volume of Hooke's law, `lam/2 (tr ε)² + mu tr (ε²)`, with the Lamé
coefficients `lam` and `mu`. -/
noncomputable def hookeEnergy (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  lam / 2 * (strain G).trace ^ 2 + mu * (strain G * strain G).trace

/-- The stress `σ(t, x)` of the displacement `u` by Hooke's law. -/
noncomputable def stress (lam mu : ℝ) (u : VectorField) : TensorField :=
  fun x => isotropicStress lam mu (gradient u x)

/-- The velocity `∂_t u` of the matter. -/
noncomputable def velocity (u : VectorField) (x : Event) : Fin 3 → ℝ :=
  fun i => partialDeriv 0 (fun y => u y i) x

/-- The spatial Laplacian `∂_j ∂_j f`. -/
noncomputable def laplacian (f : ScalarField) (x : Event) : ℝ :=
  ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ f) x

/-- The spatial curl of a vector field. -/
noncomputable def curl (u : VectorField) (x : Event) : Fin 3 → ℝ :=
  ![partialDeriv (1 : Fin 3).succ (fun y => u y 2) x
      - partialDeriv (2 : Fin 3).succ (fun y => u y 1) x,
    partialDeriv (2 : Fin 3).succ (fun y => u y 0) x
      - partialDeriv (0 : Fin 3).succ (fun y => u y 2) x,
    partialDeriv (0 : Fin 3).succ (fun y => u y 1) x
      - partialDeriv (1 : Fin 3).succ (fun y => u y 0) x]

/-- The Lagrangian density `½ ρ |∂_t u|² - W (∇u) + ρ b · u` of a body with the reference density
`ρ`, the strain energy `W` per volume and the body force `b` per mass. -/
noncomputable def lagrangianDensity (ρ : ℝ) (W : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (b u : VectorField) (x : Event) : ℝ :=
  1 / 2 * ρ * (∑ i, velocity u x i ^ 2) - W (gradient u x) + ρ * ∑ i, b x i * u x i

/-- The strain is symmetric. -/
theorem isSymm_strain (G : Matrix (Fin 3) (Fin 3) ℝ) : (strain G).IsSymm := by
  simp [strain, Matrix.IsSymm, add_comm]

/-- The trace of the strain is the trace of the gradient: the relative change of volume. -/
theorem trace_strain (G : Matrix (Fin 3) (Fin 3) ℝ) : (strain G).trace = G.trace := by
  simp only [strain, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose, smul_eq_mul]
  ring

end PhysicsMath.Elasticity.Linear
