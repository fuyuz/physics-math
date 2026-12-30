module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhysicsMath.Mathematics.HasDerivAtRules
public import PhysicsMath.Mathematics.PseudoRiemannian.TwoCoordinates
public import PhysicsMath.Relativity.BlackHoles.Rotating.Metric

/-!
# The connection of Kerr's metric

The derivatives of the components of Kerr's metric with respect to `r` and `u` (those with respect
to `v` and `φ` vanish) and all its Christoffel symbols, in the coordinates `(v, r, u, φ)` of
`Metric.lean`. They are rational functions whose denominators are powers of `Σ` and `1 - u²`.

## Physical assumptions
None: this is the geometry of a given metric.

## Main definitions
- `kerrDerivR`, `kerrDerivU`, `kerrChristoffel`

## Main results
- `matrixDeriv_kerrMetric`
- `christoffel_kerrMetric`

## References
- R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special
  Metrics*, Phys. Rev. Lett. 11, 237 (1963), doi 10.1103/PhysRevLett.11.237
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

variable {M a r u : ℝ} {y : Fin 4 → ℝ}

/-- The derivative `∂_r g` of the components of Kerr's metric. -/
noncomputable def kerrDerivR (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    2 * M * (r^2 - a^2 * u^2) / kerrSigma a r u^2,
    0,
    0,
    -2 * M * a * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^2;
    0, 0, 0, 0;
    0, 0, -2 * r / (1 - u^2), 0;
    -2 * M * a * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^2,
    0,
    0,
    -2 * (1 - u^2) * (r^5 + 2 * a^2 * r^3 * u^2 + M * a^2 * r^2 * u^2 - M * a^2 * r^2 + a^4 * r
      * u^4 - M * a^4 * u^4 + M * a^4 * u^2) / kerrSigma a r u^2]

/-- The derivative `∂_u g` of the components of Kerr's metric. -/
noncomputable def kerrDerivU (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![
    4 * M * a^2 * r * u / kerrSigma a r u^2,
    0,
    0,
    -4 * M * a * r * u * (r^2 + a^2) / kerrSigma a r u^2;
    0, 0, 0, -2 * a * u;
    0, 0, -2 * u * (r^2 + a^2) / (1 - u^2)^2, 0;
    -4 * M * a * r * u * (r^2 + a^2) / kerrSigma a r u^2,
    -2 * a * u,
    0,
    2 * u * (r^6 + 2 * a^2 * r^4 * u^2 + a^2 * r^4 - 4 * M * a^2 * r^3 * u^2 + 4 * M * a^2 *
      r^3 + a^4 * r^2 * u^4 + 2 * a^4 * r^2 * u^2 - 2 * M * a^4 * r * u^4 + 2 * M * a^4 * r +
      a^6 * u^4) / kerrSigma a r u^2]

theorem hasDerivAt_kerrMatrix_radius (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (i j : Fin 4) :
    HasDerivAt (fun s => kerrMatrix M a s u i j) (kerrDerivR M a r u i j) r := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases i <;> fin_cases j <;>
    simp only [kerrMatrix, kerrDerivR, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals field_simp
  all_goals ring

theorem hasDerivAt_kerrMatrix_cosine (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (i j : Fin 4) :
    HasDerivAt (fun s => kerrMatrix M a r s i j) (kerrDerivU M a r u i j) u := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases i <;> fin_cases j <;>
    simp only [kerrMatrix, kerrDerivU, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    apply HasDerivAt.congr_deriv <;>
    has_deriv_rules
  all_goals nonzero_factors
  all_goals field_simp
  all_goals ring

/-- The components of Kerr's metric are differentiable in `(r, u)`. -/
theorem differentiableAt_kerrMatrix (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0)
    (i j : Fin 4) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ => kerrMatrix M a p.1 p.2 i j) (r, u) := by
  have hS' : r ^ 2 + a ^ 2 * u ^ 2 ≠ 0 := hS
  fin_cases i <;> fin_cases j <;>
    simp only [kerrMatrix, kerrSigma, kerrDelta, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    fun_prop (disch := assumption)

/-- The partial derivatives of the metric: only `∂_r` and `∂_u` do not vanish. -/
theorem matrixDeriv_kerrMetric (hy : y ∈ (kerrMetric M a).domain) (c : Fin 4) :
    matrixDeriv c (kerrMetric M a).toFun y
      = ![0, kerrDerivR M a (y 1) (y 2), kerrDerivU M a (y 1) (y 2), 0] c := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  ext i j
  have h := partialDeriv_two_coords (y := y) (F := fun r u => kerrMatrix M a r u i j)
    (i := 1) (j := 2) (differentiableAt_kerrMatrix hS hu i j)
    (hasDerivAt_kerrMatrix_radius hS hu i j) (hasDerivAt_kerrMatrix_cosine hS hu i j) c
  rw [matrixDeriv_apply]
  refine h.trans ?_
  fin_cases c <;> simp

/-- The Christoffel symbols `(Γ_c)^a_b = Γ^a_{cb}` of Kerr's metric. -/
noncomputable def kerrChristoffel (M a r u : ℝ) : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![
      M * (r^2 - a^2 * u^2) * (r^2 + a^2) / kerrSigma a r u^3,
      0,
      2 * M * a^2 * r * u / kerrSigma a r u^2,
      -M * a * (1 - u^2) * (r^2 - a^2 * u^2) * (r^2 + a^2) / kerrSigma a r u^3;
      M * kerrDelta M a r * (r^2 - a^2 * u^2) / kerrSigma a r u^3,
      -M * (r^2 - a^2 * u^2) / kerrSigma a r u^2,
      0,
      -M * a * kerrDelta M a r * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^3;
      2 * M * a^2 * r * u * (1 - u^2) / kerrSigma a r u^3,
      0,
      0,
      -2 * M * a * r * u * (1 - u^2) * (r^2 + a^2) / kerrSigma a r u^3;
      M * a * (r^2 - a^2 * u^2) / kerrSigma a r u^3,
      0,
      2 * M * a * r * u / (kerrSigma a r u^2 * (1 - u^2)),
      -M * a^2 * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^3],
    !![
      0, 0, a^2 * u / kerrSigma a r u, a * r * (1 - u^2) / kerrSigma a r u;
      -M * (r^2 - a^2 * u^2) / kerrSigma a r u^2,
      0,
      a^2 * u / kerrSigma a r u,
      a * (1 - u^2) * (r^3 + M * r^2 + a^2 * r * u^2 - M * a^2 * u^2) / kerrSigma a r u^2;
      0, 0, r / kerrSigma a r u, -a * u * (1 - u^2) / kerrSigma a r u;
      0, 0, a * u / (kerrSigma a r u * (1 - u^2)), r / kerrSigma a r u],
    !![
      2 * M * a^2 * r * u / kerrSigma a r u^2,
      a^2 * u / kerrSigma a r u,
      -r * (r^2 + a^2) / (kerrSigma a r u * (1 - u^2)),
      -2 * M * a^3 * r * u * (1 - u^2) / kerrSigma a r u^2;
      0, a^2 * u / kerrSigma a r u, -r * kerrDelta M a r / (kerrSigma a r u * (1 - u^2)), 0;
      0, r / kerrSigma a r u, u * (r^2 + a^2) / (kerrSigma a r u * (1 - u^2)), 0;
      2 * M * a * r * u / (kerrSigma a r u^2 * (1 - u^2)),
      a * u / (kerrSigma a r u * (1 - u^2)),
      -a * r / (kerrSigma a r u * (1 - u^2)),
      -u * (r^4 + 2 * a^2 * r^2 * u^2 - 2 * M * a^2 * r * u^2 + 2 * M * a^2 * r + a^4 * u^4) /
        (kerrSigma a r u^2 * (1 - u^2))],
    !![
      -M * a * (1 - u^2) * (r^2 - a^2 * u^2) * (r^2 + a^2) / kerrSigma a r u^3,
      a * r * (1 - u^2) / kerrSigma a r u,
      -2 * M * a^3 * r * u * (1 - u^2) / kerrSigma a r u^2,
      -(1 - u^2) * (r^2 + a^2) * (r^5 + 2 * a^2 * r^3 * u^2 + M * a^2 * r^2 * u^2 - M * a^2 *
        r^2 + a^4 * r * u^4 - M * a^4 * u^4 + M * a^4 * u^2) / kerrSigma a r u^3;
      -M * a * kerrDelta M a r * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^3,
      a * (1 - u^2) * (r^3 + M * r^2 + a^2 * r * u^2 - M * a^2 * u^2) / kerrSigma a r u^2,
      0,
      -kerrDelta M a r * (1 - u^2) * (r^5 + 2 * a^2 * r^3 * u^2 + M * a^2 * r^2 * u^2 - M * a^2
        * r^2 + a^4 * r * u^4 - M * a^4 * u^4 + M * a^4 * u^2) / kerrSigma a r u^3;
      -2 * M * a * r * u * (1 - u^2) * (r^2 + a^2) / kerrSigma a r u^3,
      -a * u * (1 - u^2) / kerrSigma a r u,
      0,
      u * (1 - u^2) * (r^6 + 2 * a^2 * r^4 * u^2 + a^2 * r^4 - 4 * M * a^2 * r^3 * u^2 + 4 * M
        * a^2 * r^3 + a^4 * r^2 * u^4 + 2 * a^4 * r^2 * u^2 - 2 * M * a^4 * r * u^4 + 2 * M *
        a^4 * r + a^6 * u^4) / kerrSigma a r u^3;
      -M * a^2 * (1 - u^2) * (r^2 - a^2 * u^2) / kerrSigma a r u^3,
      r / kerrSigma a r u,
      -u * (r^4 + 2 * a^2 * r^2 * u^2 - 2 * M * a^2 * r * u^2 + 2 * M * a^2 * r + a^4 * u^4) /
        (kerrSigma a r u^2 * (1 - u^2)),
      -a * (1 - u^2) * (r^5 + 2 * a^2 * r^3 * u^2 + M * a^2 * r^2 * u^2 - M * a^2 * r^2 + a^4 *
        r * u^4 - M * a^4 * u^4 + M * a^4 * u^2) / kerrSigma a r u^3]]

private theorem kerrMatrix_mul_christoffel0 (hy : y ∈ (kerrMetric M a).domain) :
    kerrMatrix M a (y 1) (y 2) * kerrChristoffel M a (y 1) (y 2) 0
      = (kerrMetric M a).christoffelLower y 0 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_kerrMetric hy]
  fin_cases i <;> fin_cases j <;>
    simp [kerrMatrix, kerrChristoffel, kerrDerivR, kerrDerivU] <;>
    field_simp <;>
    (try simp only [kerrSigma, kerrDelta]) <;>
    ring

private theorem kerrMatrix_mul_christoffel1 (hy : y ∈ (kerrMetric M a).domain) :
    kerrMatrix M a (y 1) (y 2) * kerrChristoffel M a (y 1) (y 2) 1
      = (kerrMetric M a).christoffelLower y 1 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_kerrMetric hy]
  fin_cases i <;> fin_cases j <;>
    simp [kerrMatrix, kerrChristoffel, kerrDerivR, kerrDerivU] <;>
    field_simp <;>
    simp only [kerrSigma, kerrDelta] <;>
    ring

private theorem kerrMatrix_mul_christoffel2 (hy : y ∈ (kerrMetric M a).domain) :
    kerrMatrix M a (y 1) (y 2) * kerrChristoffel M a (y 1) (y 2) 2
      = (kerrMetric M a).christoffelLower y 2 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_kerrMetric hy]
  fin_cases i <;> fin_cases j <;>
    simp [kerrMatrix, kerrChristoffel, kerrDerivR, kerrDerivU] <;>
    field_simp <;>
    simp only [kerrSigma, kerrDelta] <;>
    ring

private theorem kerrMatrix_mul_christoffel3 (hy : y ∈ (kerrMetric M a).domain) :
    kerrMatrix M a (y 1) (y 2) * kerrChristoffel M a (y 1) (y 2) 3
      = (kerrMetric M a).christoffelLower y 3 := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hS' : y 1 ^ 2 + a ^ 2 * y 2 ^ 2 ≠ 0 := hS
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  simp only [ChartMetric.christoffelLower, Matrix.of_apply, matrixDeriv_kerrMetric hy]
  fin_cases i <;> fin_cases j <;>
    simp [kerrMatrix, kerrChristoffel, kerrDerivR, kerrDerivU] <;>
    field_simp <;>
    (try simp only [kerrSigma, kerrDelta]) <;>
    ring

/-- **The Christoffel symbols of Kerr's metric.** -/
theorem christoffel_kerrMetric (hy : y ∈ (kerrMetric M a).domain) (c : Fin 4) :
    (kerrMetric M a).christoffel y c = kerrChristoffel M a (y 1) (y 2) c := by
  have h : (kerrMetric M a).toFun y * kerrChristoffel M a (y 1) (y 2) c
      = (kerrMetric M a).christoffelLower y c := by
    fin_cases c
    · exact kerrMatrix_mul_christoffel0 hy
    · exact kerrMatrix_mul_christoffel1 hy
    · exact kerrMatrix_mul_christoffel2 hy
    · exact kerrMatrix_mul_christoffel3 hy
  rw [ChartMetric.christoffel, ← h, ← Matrix.mul_assoc, (kerrMetric M a).inverse_mul hy,
    Matrix.one_mul]

end PhysicsMath.Relativity.BlackHoles
