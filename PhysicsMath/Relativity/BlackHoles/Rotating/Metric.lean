module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import PhysicsMath.Mathematics.PseudoRiemannian.Metric

/-!
# Kerr's metric in coordinates that are regular at the horizon

In the coordinates `(v, r, u, φ)`, with `u = cos θ`, `Σ = r² + a² u²` and `Δ = r² - 2 M r + a²`,
the metric of a rotating black hole is

- `g_vv = 1 - 2 M r/Σ`, `g_vr = -1`, `g_vφ = 2 M a r (1 - u²)/Σ`,
- `g_rφ = a (1 - u²)`, `g_uu = -Σ/(1 - u²)`,
- `g_φφ = -(1 - u²) ((r² + a²)² - Δ a² (1 - u²))/Σ`,

and the other components vanish. Here `M` is the mass as a length, `M = G m/c²` (the Schwarzschild
radius of the library is `r_s = 2 M`), and `a = J/(m c)` is the angular momentum per mass, also a
length. The components are rational functions and `Δ` is in no denominator, so the metric is
regular where `Δ` vanishes. The chart is `Σ > 0`, `|u| < 1`; the axis `|u| = 1` and the ring
`Σ = 0` are not covered.

This file only defines the metric. That it solves Einstein's equation is in `Vacuum.lean`.

## Physical assumptions
None: this is the geometry of a given metric. `M` and `a` are inputs.

## Main definitions
- `kerrSigma`, `kerrDelta`, `kerrMatrix`, `kerrInverse`, `kerrDomain`, `kerrMetric`

## Main results
- `kerrMetric_inverse`: the inverse metric
- `det_kerrMatrix`: `det g = -Σ²`
- `kerrDomain_of_ne_zero`, `kerrDomain_zero`

## Not covered
The maximal extension, `r < 0` as a second sheet, closed timelike curves.

## References
- R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special
  Metrics*, Phys. Rev. Lett. 11, 237 (1963), doi 10.1103/PhysRevLett.11.237
- B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, Phys. Rev. 174, 1559
  (1968), doi 10.1103/PhysRev.174.1559
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

/-- `Σ = r² + a² u²`, with `u = cos θ`. -/
def kerrSigma (a r u : ℝ) : ℝ := r ^ 2 + a ^ 2 * u ^ 2

/-- `Δ = r² - 2 M r + a²`; its zeros are the horizons. -/
def kerrDelta (M a r : ℝ) : ℝ := r ^ 2 - 2 * M * r + a ^ 2

/-- The components of **Kerr's metric** in the coordinates `(v, r, u, φ)`, as a function of `r`
and `u`. -/
noncomputable def kerrMatrix (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1 - 2 * M * r / kerrSigma a r u, -1, 0, 2 * M * a * r * (1 - u ^ 2) / kerrSigma a r u;
    -1, 0, 0, a * (1 - u ^ 2);
    0, 0, -kerrSigma a r u / (1 - u ^ 2), 0;
    2 * M * a * r * (1 - u ^ 2) / kerrSigma a r u, a * (1 - u ^ 2), 0,
      -(1 - u ^ 2) * ((r ^ 2 + a ^ 2) ^ 2 - kerrDelta M a r * a ^ 2 * (1 - u ^ 2))
        / kerrSigma a r u]

/-- The inverse of Kerr's metric. -/
noncomputable def kerrInverse (M a r u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-a ^ 2 * (1 - u ^ 2) / kerrSigma a r u, -(r ^ 2 + a ^ 2) / kerrSigma a r u, 0,
      -a / kerrSigma a r u;
    -(r ^ 2 + a ^ 2) / kerrSigma a r u, -kerrDelta M a r / kerrSigma a r u, 0,
      -a / kerrSigma a r u;
    0, 0, -(1 - u ^ 2) / kerrSigma a r u, 0;
    -a / kerrSigma a r u, -a / kerrSigma a r u, 0, -1 / (kerrSigma a r u * (1 - u ^ 2))]

/-- The chart: `Σ > 0` and `|u| < 1`. The coordinates are `(v, r, u, φ)`. -/
def kerrDomain (a : ℝ) : Set (Fin 4 → ℝ) := {y | 0 < kerrSigma a (y 1) (y 2) ∧ y 2 ^ 2 < 1}

theorem isOpen_kerrDomain (a : ℝ) : IsOpen (kerrDomain a) := by
  have h₁ : Continuous fun y : Fin 4 → ℝ => kerrSigma a (y 1) (y 2) := by
    unfold kerrSigma
    fun_prop
  have h₂ : Continuous fun y : Fin 4 → ℝ => y 2 ^ 2 := by fun_prop
  exact (isOpen_lt continuous_const h₁).inter (isOpen_lt h₂ continuous_const)

/-- For `a ≠ 0` the chart is `|u| < 1` without the ring `r = 0`, `u = 0`. -/
theorem kerrDomain_of_ne_zero {a : ℝ} (ha : a ≠ 0) :
    kerrDomain a = {y | (y 1 ≠ 0 ∨ y 2 ≠ 0) ∧ y 2 ^ 2 < 1} := by
  ext y
  refine and_congr_left fun _ => ?_
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hn
    rw [not_or, not_not, not_not] at hn
    simp [kerrSigma, hn.1, hn.2] at h
  · unfold kerrSigma
    rcases h with h | h
    · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)
    · exact add_pos_of_nonneg_of_pos (by positivity) (by positivity)

/-- For `a = 0` the chart is `r ≠ 0`, `|u| < 1`. -/
theorem kerrDomain_zero : kerrDomain 0 = {y | y 1 ≠ 0 ∧ y 2 ^ 2 < 1} := by
  ext y
  refine and_congr_left fun _ => ?_
  simp [kerrSigma, sq_pos_iff]

variable {M a r u : ℝ} {y : Fin 4 → ℝ}

/-- In the chart neither `Σ` nor `1 - u²` vanishes. -/
theorem ne_zero_of_mem_kerrDomain (hy : y ∈ kerrDomain a) :
    kerrSigma a (y 1) (y 2) ≠ 0 ∧ 1 - y 2 ^ 2 ≠ 0 :=
  ⟨hy.1.ne', (sub_pos.2 hy.2).ne'⟩

theorem kerrMatrix_mul_kerrInverse (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0) :
    kerrMatrix M a r u * kerrInverse M a r u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [kerrMatrix, kerrInverse] <;> field_simp <;>
    (try simp only [kerrSigma, kerrDelta]) <;> ring

/-- **`det g = -Σ²`**. -/
theorem det_kerrMatrix (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0) :
    (kerrMatrix M a r u).det = -kerrSigma a r u ^ 2 := by
  simp [kerrMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  field_simp
  simp only [kerrSigma, kerrDelta]
  ring

/-- The components of Kerr's metric are smooth in the chart. -/
theorem contDiffAt_kerrMatrix (hy : y ∈ kerrDomain a) (i j : Fin 4) :
    ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => kerrMatrix M a (z 1) (z 2) i j) y := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  have hr : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 1) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 1).contDiffAt
  have hθ : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z 2) y :=
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) 2).contDiffAt
  unfold kerrSigma at hS
  fin_cases i <;> fin_cases j <;> simp [kerrMatrix, kerrSigma, kerrDelta] <;>
    fun_prop (disch := assumption)

/-- **Kerr's metric** as a metric on the chart `Σ > 0`, `|u| < 1`, for the mass length `M` and the
angular momentum per mass `a`. -/
noncomputable def kerrMetric (M a : ℝ) : ChartMetric 4 where
  domain := kerrDomain a
  isOpen_domain := isOpen_kerrDomain a
  toFun y := kerrMatrix M a (y 1) (y 2)
  isSymm y _ := by
    refine Matrix.IsSymm.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [kerrMatrix]
  det_ne_zero y hy := by
    obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
    rw [det_kerrMatrix hS hu]
    exact neg_ne_zero.2 (pow_ne_zero 2 hS)
  smooth _ hy i j := contDiffAt_kerrMatrix hy i j

/-- The inverse of Kerr's metric in the chart. -/
theorem kerrMetric_inverse (hy : y ∈ kerrDomain a) :
    (kerrMetric M a).inverse y = kerrInverse M a (y 1) (y 2) := by
  obtain ⟨hS, hu⟩ := ne_zero_of_mem_kerrDomain hy
  exact Matrix.inv_eq_right_inv (kerrMatrix_mul_kerrInverse hS hu)

end PhysicsMath.Relativity.BlackHoles
