module

public import PhysicsMath.Mathematics.SpacetimeOperators
public import Mathlib.Analysis.Calculus.Deriv.Prod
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
- `gradient`, `tensorDivergence`, `materialDeriv`; the divergence and the Laplacian are
  `spatialDiv` and `spatialLaplacian` of `Mathematics/SpacetimeOperators`
- `outflow`: the amount that leaves a box during a time interval
- `IsBalanced ρ q s`: the integral balance law of a quantity with density `ρ`, flux `q` and
  source `s`
- `isotropicStress lam mu G`: `lam (tr G) 1 + mu (G + Gᵀ)`

## Main results
- `hasDerivAt_event`: a curve of events is differentiated componentwise
- `tensorDivergence_isotropicStress`: `∂_j σ_ij = (lam + mu) ∂_i (div u) + mu Δu_i` for the
  isotropic stress of the gradient of `u`

## References
- L. D. Landau, E. M. Lifshitz, *Fluid Mechanics*, §1, §2, §7, §15
- L. D. Landau, E. M. Lifshitz, *Theory of Elasticity*, §1, §2, §4
- M. E. Gurtin, *An Introduction to Continuum Mechanics*, Ch. V
-/

@[expose] public section

open MeasureTheory Set PhysicsMath.Mathematics
open scoped ContDiff Matrix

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

/-- A uniform gravity: the acceleration `g` of free fall in the direction `-x₃`. -/
def gravity (g : ℝ) : VectorField := fun _ => ![0, 0, -g]

/-- The spatial gradient of a vector field, `G_ij = ∂_j u_i`. -/
noncomputable def gradient (u : VectorField) (x : Event) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => partialDeriv j.succ (fun y => u y i) x

/-- The spatial divergence of a tensor field in its second index, `∂_j σ_ij`. For a stress it is the
force per volume that the surrounding matter exerts. -/
noncomputable def tensorDivergence (σ : TensorField) (x : Event) (i : Fin 3) : ℝ :=
  ∑ j, partialDeriv j.succ (fun y => σ y i j) x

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

/-- A curve of events: if the time and the position have derivatives `τ'` and `w`, the event has
the derivative `(τ', w)`. -/
theorem hasDerivAt_event {τ : ℝ → ℝ} {γ : ℝ → Fin 3 → ℝ} {τ' s : ℝ} {w : Fin 3 → ℝ}
    (hτ : HasDerivAt τ τ' s) (hγ : HasDerivAt γ w s) :
    HasDerivAt (fun r => event (τ r) (γ r)) (event τ' w) s := by
  refine hasDerivAt_pi.2 fun κ => ?_
  refine Fin.cases ?_ (fun i => ?_) κ
  · simpa using hτ
  · simpa using hasDerivAt_pi.1 hγ i

/-- An event depends continuously on its time and its position. -/
theorem _root_.Continuous.event {α : Type*} [TopologicalSpace α] {τ : α → ℝ}
    {γ : α → Fin 3 → ℝ} (hτ : Continuous τ) (hγ : Continuous γ) :
    Continuous fun a => ContinuumMechanics.event (τ a) (γ a) :=
  hτ.matrixVecCons hγ

/-- An event depends smoothly on its time and its position. -/
theorem contDiff_event {n : ℕ∞ω} :
    ContDiff ℝ n fun p : ℝ × (Fin 3 → ℝ) => event p.1 p.2 :=
  contDiff_pi.2 fun κ => Fin.cases contDiff_fst
    (fun j => (contDiff_pi.1 (contDiff_id (E := Fin 3 → ℝ)) j).comp contDiff_snd) κ

/-- The derivative of an event in the time, at a fixed position. -/
theorem hasDerivAt_event_time (x : Fin 3 → ℝ) (s : ℝ) :
    HasDerivAt (fun r => event r x) (Pi.single 0 1) s := by
  have he : event 1 0 = (Pi.single 0 1 : Event) := by
    funext κ
    refine Fin.cases ?_ (fun i => ?_) κ <;> simp
  exact he ▸ hasDerivAt_event (hasDerivAt_id' s) (hasDerivAt_const s x)

/-- A field at a fixed time is as smooth as the field. -/
theorem contDiff_comp_event {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ∞ω} {f : Event → E} (hf : ContDiff ℝ n f) (t : ℝ) :
    ContDiff ℝ n fun y => f (event t y) :=
  hf.comp ((contDiff_event (n := n)).comp (contDiff_const.prodMk contDiff_id))

/-- The derivative in space of a field at a fixed time. -/
theorem partialDeriv_comp_event {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Event → E} {t : ℝ} {y : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (event t y))
    (j : Fin 3) :
    partialDeriv j (fun y => f (event t y)) y = partialDeriv j.succ f (event t y) :=
  partialDeriv_comp_cons hf j

/-- The derivative in time of a field at a fixed place. -/
theorem hasDerivAt_comp_event_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Event → E} {t : ℝ} {y : Fin 3 → ℝ} (hf : DifferentiableAt ℝ f (event t y)) :
    HasDerivAt (fun s => f (event s y)) (partialDeriv 0 f (event t y)) t :=
  hf.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_event_time y t)

/-- The divergence is the trace of the gradient. -/
theorem trace_gradient (u : VectorField) (x : Event) :
    (gradient u x).trace = spatialDiv u x := rfl

/-- `isotropicStress` is symmetric. -/
theorem isSymm_isotropicStress (lam mu : ℝ) (G : Matrix (Fin 3) (Fin 3) ℝ) :
    (isotropicStress lam mu G).IsSymm := by
  simp [isotropicStress, Matrix.IsSymm, add_comm]

theorem contDiff_isotropicStress_gradient {lam mu : ℝ} {u : VectorField} {n : ℕ∞ω}
    (hu : ContDiff ℝ (n + 1) u) (i j : Fin 3) :
    ContDiff ℝ n fun x => isotropicStress lam mu (gradient u x) i j := by
  have h : ∀ k l : Fin 3, ContDiff ℝ n fun x => gradient u x k l := fun k l =>
    contDiff_partialDeriv (contDiff_pi.1 hu k)
  simp only [isotropicStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
    smul_eq_mul, trace_gradient]
  exact ((contDiff_const.mul (contDiff_spatialDiv hu)).mul contDiff_const).add
    (contDiff_const.mul ((h i j).add (h j i)))

/-- The divergence of the isotropic stress of the gradient of a `C²` field:
`∂_j σ_ij = (lam + mu) ∂_i (div u) + mu Δu_i`. It is the force per volume in Hooke's law and the
viscous force per volume in a Newtonian fluid with constant coefficients. -/
theorem tensorDivergence_isotropicStress {lam mu : ℝ} {u : VectorField} (hu : ContDiff ℝ 2 u)
    (x : Event) (i : Fin 3) :
    tensorDivergence (fun y => isotropicStress lam mu (gradient u y)) x i
      = (lam + mu) * partialDeriv i.succ (spatialDiv u) x
          + mu * spatialLaplacian (fun y => u y i) x := by
  have hd : ∀ (κ : Fin 4) (k : Fin 3), DifferentiableAt ℝ (partialDeriv κ fun y => u y k) x :=
    fun κ k => (contDiff_partialDeriv (n := 1) (contDiff_pi.1 hu k)).differentiable one_ne_zero x
  have hdiv : DifferentiableAt ℝ (spatialDiv u) x :=
    (contDiff_spatialDiv (m := 1) hu).differentiable one_ne_zero x
  have hterm : ∀ j : Fin 3,
      partialDeriv j.succ (fun y => isotropicStress lam mu (gradient u y) i j) x
        = lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * partialDeriv j.succ (spatialDiv u) x
          + mu * (partialDeriv j.succ (partialDeriv j.succ fun y => u y i) x
            + partialDeriv i.succ (partialDeriv j.succ fun y => u y j) x) := by
    intro j
    have hfun : (fun y => isotropicStress lam mu (gradient u y) i j)
        = fun y => lam * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * spatialDiv u y
          + mu * (partialDeriv j.succ (fun z => u z i) y
            + partialDeriv i.succ (fun z => u z j) y) := by
      funext y
      simp only [isotropicStress, Matrix.add_apply, Matrix.smul_apply, Matrix.transpose_apply,
        smul_eq_mul, trace_gradient]
      simp only [gradient, Matrix.of_apply]
      ring
    have h := (hd j.succ i).fun_add (hd i.succ j)
    rw [hfun, partialDeriv_add (hdiv.const_mul _) (h.const_mul _),
      partialDeriv_const_mul _ hdiv, partialDeriv_const_mul _ h,
      partialDeriv_add (hd _ _) (hd _ _), partialDeriv_comm (contDiff_pi.1 hu j) j.succ i.succ]
  have hsum : ∑ j : Fin 3, partialDeriv i.succ (partialDeriv j.succ fun y => u y j) x
      = partialDeriv i.succ (spatialDiv u) x :=
    (partialDeriv_sum fun j _ => hd j.succ j).symm
  simp only [tensorDivergence, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum,
    Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, spatialLaplacian]
  ring

end PhysicsMath.ContinuumMechanics
