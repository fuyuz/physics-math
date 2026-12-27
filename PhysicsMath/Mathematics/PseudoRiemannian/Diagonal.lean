module

public import PhysicsMath.Mathematics.PseudoRiemannian.Metric

/-!
# Diagonal metrics

The Christoffel symbols of a metric `g = diag(h_0, …, h_(n-1))`. Pure geometry; no physical
assumption is used.

## Main definitions
- `ChartMetric.ofDiagonal`: the metric with the diagonal entries `h_a`

## Main results
- `ChartMetric.christoffel_ofDiagonal`:
  `Γ^a_{cb} = (δ_ab ∂_c h_a + δ_ac ∂_b h_a - δ_cb ∂_a h_c) / (2 h_a)`

## References
- R. M. Wald, *General Relativity*, §3.4
-/

@[expose] public section

open scoped ContDiff Topology Matrix

namespace PhysicsMath.Mathematics.PseudoRiemannian.ChartMetric

variable {n : ℕ} (U : Set (Fin n → ℝ)) (hU : IsOpen U) (h : Fin n → (Fin n → ℝ) → ℝ)
  (hh : ∀ a, ContDiffOn ℝ ∞ (h a) U) (hne : ∀ y ∈ U, ∀ a, h a y ≠ 0)

/-- The metric `diag(h_0, …, h_(n-1))` on an open set where no entry vanishes. -/
noncomputable def ofDiagonal : ChartMetric n where
  domain := U
  isOpen_domain := hU
  toFun y := Matrix.diagonal fun a => h a y
  isSymm _ _ := Matrix.diagonal_transpose _
  det_ne_zero y hy := by
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun a _ => hne y hy a
  smooth y hy a b := by
    by_cases hab : a = b
    · subst hab
      simp only [Matrix.diagonal_apply_eq]
      exact (hh a).contDiffAt (hU.mem_nhds hy)
    · simp only [Matrix.diagonal_apply_ne _ hab]
      exact contDiffAt_const

variable {U hU h hh hne} {x : Fin n → ℝ}

theorem inverse_ofDiagonal (hx : x ∈ U) :
    (ofDiagonal U hU h hh hne).inverse x = Matrix.diagonal fun a => (h a x)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  change Matrix.diagonal (fun a => h a x) * _ = 1
  rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun a => mul_inv_cancel₀ (hne x hx a))

theorem matrixDeriv_ofDiagonal (c a b : Fin n) :
    matrixDeriv c (ofDiagonal U hU h hh hne).toFun x a b
      = if a = b then partialDeriv c (h a) x else 0 := by
  change partialDeriv c (fun y => Matrix.diagonal (fun a => h a y) a b) x = _
  split
  · next hab => subst hab; simp only [Matrix.diagonal_apply_eq]
  · next hab => simp only [Matrix.diagonal_apply_ne _ hab, partialDeriv_const]

/-- The Christoffel symbols of a diagonal metric:
`Γ^a_{cb} = (δ_ab ∂_c h_a + δ_ac ∂_b h_a - δ_cb ∂_a h_c) / (2 h_a)`. -/
theorem christoffel_ofDiagonal (hx : x ∈ U) (c a b : Fin n) :
    (ofDiagonal U hU h hh hne).christoffel x c a b
      = ((if a = b then partialDeriv c (h a) x else 0)
        + (if a = c then partialDeriv b (h a) x else 0)
        - (if c = b then partialDeriv a (h c) x else 0)) / (2 * h a x) := by
  rw [christoffel, inverse_ofDiagonal hx, Matrix.diagonal_mul, christoffelLower, Matrix.of_apply,
    matrixDeriv_ofDiagonal, matrixDeriv_ofDiagonal, matrixDeriv_ofDiagonal]
  have := hne x hx a
  field_simp

end PhysicsMath.Mathematics.PseudoRiemannian.ChartMetric
