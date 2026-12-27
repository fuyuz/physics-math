module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhysicsMath.Mathematics.PartialDeriv

/-!
# Fields of a continuous medium

Definitions only; nothing is assumed about nature here. The theories of elastic bodies and of fluids
share them.

## Conventions
- Space and time are Newtonian. An event is `(t, x₁, x₂, x₃) : Fin 4 → ℝ`, so `∂_t` is
  `partialDeriv 0` and `∂_i` is `partialDeriv i.succ` for `i : Fin 3`.
- Fields are given in an inertial frame, in Cartesian components, as functions of the time and of
  the position in space (the Eulerian description).
- The medium fills all of space. Boundaries are **not covered**.
- The stress is `σ i j`: the `i`-th component of the force per area on a surface with normal `e_j`,
  exerted by the matter on the side to which the normal points. Tension is positive, and a pressure
  `p` is the stress `-p δ_ij`.

## Main definitions
- `Event`, `event t x`, `ScalarField`, `VectorField`, `TensorField`
- `gradient`, `divergence`, `tensorDivergence`, `laplacian`, `materialDeriv`
- `outflow`: the amount that leaves a box during a time interval
- `IsBalanced ρ q s`: the integral balance law of a quantity with density `ρ`, flux `q` and
  source `s`
- `isotropicStress lam mu G`: `lam (tr G) 1 + mu (G + Gᵀ)`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2, §7, §15
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §1, §2, §4
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open scoped Matrix

namespace PhysicsMath.ContinuumMechanics

/-- An event of Newtonian spacetime in an inertial frame: `(t, x₁, x₂, x₃)`. -/
abbrev Event := Fin 4 → ℝ

/-- The event at the time `t` and the position `x`. -/
def event (t : ℝ) (x : Fin 3 → ℝ) : Event := Matrix.vecCons t x

/-- A scalar field, such as the density or the pressure. -/
abbrev ScalarField := Event → ℝ

/-- A vector field, such as the velocity: Cartesian components at every event. -/
abbrev VectorField := Event → Fin 3 → ℝ

/-- A field of matrices, such as the stress: Cartesian components at every event. -/
abbrev TensorField := Event → Matrix (Fin 3) (Fin 3) ℝ

/-- The spatial gradient of a vector field, `G_ij = ∂_j u_i`. -/
noncomputable def gradient (u : VectorField) (x : Event) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => partialDeriv j.succ (fun y => u y i) x

/-- The spatial divergence of a vector field, `∂_i u_i`. -/
noncomputable def divergence (u : VectorField) (x : Event) : ℝ :=
  ∑ i, partialDeriv i.succ (fun y => u y i) x

/-- The spatial divergence of a tensor field in its second index, `∂_j σ_ij`. For a stress it is the
force per volume that the surrounding matter exerts. -/
noncomputable def tensorDivergence (σ : TensorField) (x : Event) (i : Fin 3) : ℝ :=
  ∑ j, partialDeriv j.succ (fun y => σ y i j) x

/-- The Laplacian in space, `Δf = ∂_j ∂_j f`. -/
noncomputable def laplacian (f : ScalarField) (x : Event) : ℝ :=
  ∑ j : Fin 3, partialDeriv j.succ (partialDeriv j.succ f) x

/-- The material derivative `∂_t f + v_j ∂_j f`: the rate of change of `f` seen by a particle that
moves with the medium. -/
noncomputable def materialDeriv (v : VectorField) (f : ScalarField) (x : Event) : ℝ :=
  partialDeriv 0 f x + ∑ j, v x j * partialDeriv j.succ f x

/-- The amount of a quantity with flux `q` that leaves the box with corners `a` and `b` between the
times `t₀` and `t₁`. For each direction `i` it is the integral of `q_i` over the face `x_i = b_i`
minus that over the face `x_i = a_i`. The integration variable consists of the time and the two
other coordinates. -/
noncomputable def outflow (q : VectorField) (t₀ t₁ : ℝ) (a b : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (event t₀ a ∘ i.succ.succAbove) (event t₁ b ∘ i.succ.succAbove),
        q (i.succ.insertNth (b i) y) i)
      - ∫ y in Icc (event t₀ a ∘ i.succ.succAbove) (event t₁ b ∘ i.succ.succAbove),
        q (i.succ.insertNth (a i) y) i)

/-- **Integral balance law** of a quantity with density `ρ`, flux `q` and source `s`: in every box
and during every time interval, the amount in the box changes by what the source produces minus what
flows out. A quantity with `s = 0` is conserved.

The definition is meant for continuous fields: the Lean integral of a non-integrable function is
zero. -/
def IsBalanced (ρ : ScalarField) (q : VectorField) (s : ScalarField) : Prop :=
  ∀ (t₀ t₁ : ℝ) (a b : Fin 3 → ℝ), t₀ ≤ t₁ → a ≤ b →
    (∫ x in Icc a b, ρ (event t₁ x)) - ∫ x in Icc a b, ρ (event t₀ x)
      = (∫ y in Icc (event t₀ a) (event t₁ b), s y) - outflow q t₀ t₁ a b

/-- The matrix `lam (tr G) 1 + mu (G + Gᵀ)`. With the gradient `G` of the displacement it is the
stress of Hooke's law, and `lam` and `mu` are the Lamé coefficients. With the gradient of the
velocity it is the viscous stress of a Newtonian fluid. -/
def isotropicStress (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (lam * G.trace) • (1 : Matrix (Fin 3) (Fin 3) ℝ) + mu • (G + Gᵀ)

@[simp]
theorem event_zero (t : ℝ) (x : Fin 3 → ℝ) : event t x 0 = t := rfl

@[simp]
theorem event_succ (t : ℝ) (x : Fin 3 → ℝ) (i : Fin 3) : event t x i.succ = x i := rfl

/-- The divergence is the trace of the gradient. -/
theorem trace_gradient (u : VectorField) (x : Event) :
    (gradient u x).trace = divergence u x := rfl

/-- `isotropicStress` is symmetric. -/
theorem isSymm_isotropicStress (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicStress lam mu G).IsSymm := by
  simp [isotropicStress, Matrix.IsSymm, add_comm]

end PhysicsMath.ContinuumMechanics
