module

public import PhysicsMath.Mathematics.PseudoRiemannian.Calculus

/-!
# Metrics in a coordinate chart and the Levi-Civita connection

A pseudo-Riemannian metric, of any signature, on an open set `U` of `Fin n → ℝ`: a matrix `g_ab(x)`
that is symmetric, invertible and smooth on `U`. Pure geometry; no physical assumption is used.

Only one coordinate chart is treated. The global structure of a manifold (several charts, topology),
singularities and spinors are not covered.

## Conventions
- A connection is given by its Christoffel symbols, as one matrix `Γ_c` for each direction `c`,
  with `(Γ_c)^a_b = Γ^a_{cb}`. The covariant derivative of a vector is `∇_c V = ∂_c V + Γ_c V`.
- The components `toFun x a b` of the metric have both indices down.

## Main definitions
- `ChartMetric n`: a metric on an open set of `Fin n → ℝ`
- `ChartMetric.christoffel`: `Γ^a_{cb} = ½ g^ad (∂_c g_db + ∂_b g_dc - ∂_d g_cb)`

## Main results
- `ChartMetric.christoffel_symm`, `ChartMetric.matrixDeriv_metric`: the Levi-Civita connection is
  symmetric and the metric is covariantly constant for it
- `ChartMetric.christoffel_unique`: it is the only such connection
- `ChartMetric.matrixDeriv_inverse`: the inverse metric is covariantly constant

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §85, §86
- R. M. Wald, *General Relativity*, §3.1
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open Filter

namespace PhysicsMath.Mathematics.PseudoRiemannian

/-- A pseudo-Riemannian metric, of any signature, on an open set of `Fin n → ℝ`: the chart. -/
structure ChartMetric (n : ℕ) where
  /-- The open set of coordinate values that the chart covers. -/
  domain : Set (Fin n → ℝ)
  isOpen_domain : IsOpen domain
  /-- The components `g_ab(x)`. Their values outside `domain` have no meaning. -/
  toFun : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ
  isSymm : ∀ x ∈ domain, (toFun x).IsSymm
  det_ne_zero : ∀ x ∈ domain, (toFun x).det ≠ 0
  smooth : ∀ x ∈ domain, SmoothMatrixAt toFun x

namespace ChartMetric

variable {n : ℕ} (g : ChartMetric n) {x : Fin n → ℝ}

theorem eventually_mem (hx : x ∈ g.domain) : ∀ᶠ y in 𝓝 x, y ∈ g.domain :=
  g.isOpen_domain.mem_nhds hx

theorem transpose_eq (hx : x ∈ g.domain) : (g.toFun x)ᵀ = g.toFun x := g.isSymm x hx

theorem apply_comm (hx : x ∈ g.domain) (a b : Fin n) : g.toFun x a b = g.toFun x b a :=
  (g.isSymm x hx).apply b a

/-- The inverse metric `g^ab(x)`. -/
noncomputable def inverse (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := (g.toFun x)⁻¹

theorem inverse_mul (hx : x ∈ g.domain) : g.inverse x * g.toFun x = 1 :=
  Matrix.nonsing_inv_mul _ (g.det_ne_zero x hx).isUnit

theorem mul_inverse (hx : x ∈ g.domain) : g.toFun x * g.inverse x = 1 :=
  Matrix.mul_nonsing_inv _ (g.det_ne_zero x hx).isUnit

theorem inverse_transpose (hx : x ∈ g.domain) : (g.inverse x)ᵀ = g.inverse x := by
  rw [inverse, Matrix.transpose_nonsing_inv, g.transpose_eq hx]

theorem inverse_comm (hx : x ∈ g.domain) (a b : Fin n) : g.inverse x a b = g.inverse x b a :=
  congrFun (congrFun (g.inverse_transpose hx) b) a

theorem smooth_inverse (hx : x ∈ g.domain) : SmoothMatrixAt g.inverse x :=
  (g.smooth x hx).inv (g.det_ne_zero x hx)

theorem matrixDeriv_toFun_transpose (hx : x ∈ g.domain) (c : Fin n) :
    (matrixDeriv c g.toFun x)ᵀ = matrixDeriv c g.toFun x := by
  rw [← matrixDeriv_transpose]
  exact matrixDeriv_congr ((g.eventually_mem hx).mono fun y hy => g.transpose_eq hy)

/-- The Christoffel symbols with all indices down,
`Γ_{d,cb} = ½ (∂_c g_db + ∂_b g_dc - ∂_d g_cb)`, as the matrix with entries `(d, b)`. -/
noncomputable def christoffelLower (x : Fin n → ℝ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun d b => (matrixDeriv c g.toFun x d b + matrixDeriv b g.toFun x d c
    - matrixDeriv d g.toFun x c b) / 2

/-- The **Christoffel symbols** `Γ^a_{cb}` of the Levi-Civita connection, as the matrix
`(Γ_c)^a_b`. -/
noncomputable def christoffel (x : Fin n → ℝ) (c : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  g.inverse x * g.christoffelLower x c

theorem mul_christoffel (hx : x ∈ g.domain) (c : Fin n) :
    g.toFun x * g.christoffel x c = g.christoffelLower x c := by
  rw [christoffel, ← Matrix.mul_assoc, g.mul_inverse hx, Matrix.one_mul]

theorem christoffelLower_symm (hx : x ∈ g.domain) (c a b : Fin n) :
    g.christoffelLower x c a b = g.christoffelLower x b a c := by
  have h := congrFun (congrFun (g.matrixDeriv_toFun_transpose hx a) b) c
  rw [Matrix.transpose_apply] at h
  simp only [christoffelLower, Matrix.of_apply]
  rw [h]
  ring

/-- The Levi-Civita connection is symmetric: `Γ^a_{cb} = Γ^a_{bc}`. -/
theorem christoffel_symm (hx : x ∈ g.domain) (c a b : Fin n) :
    g.christoffel x c a b = g.christoffel x b a c := by
  simp only [christoffel, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun d _ => by rw [g.christoffelLower_symm hx]

/-- **The metric is covariantly constant**: `∂_c g = Γ_cᵀ g + g Γ_c`, that is, `∇_c g_ab = 0`. -/
theorem matrixDeriv_metric (hx : x ∈ g.domain) (c : Fin n) :
    matrixDeriv c g.toFun x
      = (g.christoffel x c)ᵀ * g.toFun x + g.toFun x * g.christoffel x c := by
  have h : (g.christoffel x c)ᵀ * g.toFun x = (g.christoffelLower x c)ᵀ := by
    rw [← g.mul_christoffel hx, Matrix.transpose_mul, g.transpose_eq hx]
  rw [h, g.mul_christoffel hx]
  ext a b
  have h1 := congrFun (congrFun (g.matrixDeriv_toFun_transpose hx c) a) b
  have h2 := congrFun (congrFun (g.matrixDeriv_toFun_transpose hx a) b) c
  have h3 := congrFun (congrFun (g.matrixDeriv_toFun_transpose hx b) a) c
  rw [Matrix.transpose_apply] at h1 h2 h3
  simp only [Matrix.add_apply, Matrix.transpose_apply, christoffelLower, Matrix.of_apply]
  rw [h1, h2, h3]
  ring

/-- **Uniqueness of the Levi-Civita connection**: a symmetric connection `Γ` for which the metric is
covariantly constant at `x` has the Christoffel symbols of `g` at `x`. -/
theorem christoffel_unique (hx : x ∈ g.domain) (Γ : Fin n → Matrix (Fin n) (Fin n) ℝ)
    (hsymm : ∀ c a b, Γ c a b = Γ b a c)
    (hcompat : ∀ c, matrixDeriv c g.toFun x = (Γ c)ᵀ * g.toFun x + g.toFun x * Γ c) :
    Γ = g.christoffel x := by
  set L : Fin n → Matrix (Fin n) (Fin n) ℝ := fun c => g.toFun x * Γ c with hL
  have Lsymm : ∀ c a b, L c a b = L b a c := fun c a b => by
    simp only [hL, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun d _ => by rw [hsymm]
  have Ldg : ∀ c a b, matrixDeriv c g.toFun x a b = L c b a + L c a b := fun c a b => by
    have h : (Γ c)ᵀ * g.toFun x = (L c)ᵀ := by
      rw [hL, Matrix.transpose_mul, g.transpose_eq hx]
    rw [hcompat c, h, Matrix.add_apply, Matrix.transpose_apply]
  have hlow : ∀ c, L c = g.christoffelLower x c := fun c => by
    ext a b
    simp only [christoffelLower, Matrix.of_apply, Ldg]
    rw [Lsymm b c a, Lsymm b a c, Lsymm a b c]
    ring
  funext c
  rw [christoffel, ← hlow, hL, ← Matrix.mul_assoc, g.inverse_mul hx, Matrix.one_mul]

/-- **The inverse metric is covariantly constant**: `∂_c g⁻¹ = -(Γ_c g⁻¹ + g⁻¹ Γ_cᵀ)`. -/
theorem matrixDeriv_inverse (hx : x ∈ g.domain) (c : Fin n) :
    matrixDeriv c g.inverse x
      = -(g.christoffel x c * g.inverse x + g.inverse x * (g.christoffel x c)ᵀ) := by
  have h0 : matrixDeriv c (fun y => g.toFun y * g.inverse y) x = 0 := by
    rw [← matrixDeriv_const c (1 : Matrix (Fin n) (Fin n) ℝ) x]
    exact matrixDeriv_congr ((g.eventually_mem hx).mono fun y hy => g.mul_inverse hy)
  rw [matrixDeriv_mul (g.smooth x hx) (g.smooth_inverse hx), g.matrixDeriv_metric hx] at h0
  have h1 := congrArg (g.inverse x * ·) (eq_neg_of_add_eq_zero_right h0)
  simp only [← Matrix.mul_assoc, g.inverse_mul hx, Matrix.one_mul, Matrix.mul_neg,
    Matrix.mul_add, Matrix.add_mul] at h1
  rw [h1, Matrix.mul_assoc (g.inverse x * (g.christoffel x c)ᵀ), g.mul_inverse hx,
    Matrix.mul_one, add_comm]

theorem smooth_christoffelLower (hx : x ∈ g.domain) (c : Fin n) :
    SmoothMatrixAt (fun y => g.christoffelLower y c) x := fun d b =>
  ((((g.smooth x hx).matrixDeriv d b).add ((g.smooth x hx).matrixDeriv d c)).sub
    ((g.smooth x hx).matrixDeriv c b)).div_const 2

theorem smooth_christoffel (hx : x ∈ g.domain) (c : Fin n) :
    SmoothMatrixAt (fun y => g.christoffel y c) x :=
  (g.smooth_inverse hx).mul (g.smooth_christoffelLower hx c)

/-- The Christoffel symbols only depend on the metric near the point. -/
theorem christoffel_congr {g g' : ChartMetric n} (h : g.toFun =ᶠ[𝓝 x] g'.toFun) :
    g.christoffel x = g'.christoffel x := by
  funext c
  have hd : ∀ i, matrixDeriv i g.toFun x = matrixDeriv i g'.toFun x := fun i =>
    matrixDeriv_congr h
  simp only [christoffel, inverse, christoffelLower, hd, h.eq_of_nhds]

end ChartMetric

end PhysicsMath.Mathematics.PseudoRiemannian
