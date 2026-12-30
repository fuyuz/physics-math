module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Mathematics.PseudoRiemannian.Coordinates
public import PhysicsMath.Relativity.BlackHoles.Horizons.EddingtonFinkelstein
public import PhysicsMath.Relativity.BlackHoles.Rotating.Metric

/-!
# Without rotation Kerr's metric is Schwarzschild's

For `a = 0` and with `u = cos θ`, Kerr's metric of `Metric.lean` is the ingoing
Eddington–Finkelstein form `(1 - 2M/r) dv² - 2 dv dr - r² (dθ² + sin² θ dφ²)` of the metric of a
black hole that does not rotate, with the Schwarzschild radius `r_s = 2 M`.

## Physical assumptions
None: this compares two given metrics.

## Main definitions
- `kerrPolarAngle`: the change of coordinates `u = cos θ`

## Main results
- `kerrMetric_zero_pullback`

## References
- R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special
  Metrics*, Phys. Rev. Lett. 11, 237 (1963), doi 10.1103/PhysRevLett.11.237
-/

@[expose] public section

open scoped ContDiff Topology Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian

namespace PhysicsMath.Relativity.BlackHoles

private theorem jacobian_polarAngle (y : Fin 4 → ℝ) :
    jacobian (fun z => ![z 0, z 1, Real.cos (z 2), z 3]) y
      = Matrix.diagonal ![1, 1, -Real.sin (y 2), 1] := by
  ext i j
  have h : ∀ k : Fin 4, partialDeriv j (fun z : Fin 4 → ℝ => z k) y = if j = k then 1 else 0 :=
    fun k => partialDeriv_coord (F := fun s => s) (hasDerivAt_id' (y k)) j
  have hc : partialDeriv j (fun z : Fin 4 → ℝ => Real.cos (z 2)) y
      = if j = 2 then -Real.sin (y 2) else 0 :=
    partialDeriv_coord (Real.hasDerivAt_cos (y 2)) j
  fin_cases i <;> simp [jacobian, h, hc] <;> fin_cases j <;> simp

/-- The change of coordinates `(v, r, θ, φ) ↦ (v, r, cos θ, φ)`, into Kerr's metric with
`a = 0`, on `r > 0`, `0 < θ < π`. -/
noncomputable def kerrPolarAngle (M : ℝ) : (kerrMetric M 0).CoordChange where
  domain := eddingtonDomain
  isOpen_domain := isOpen_eddingtonDomain
  toFun y := ![y 0, y 1, Real.cos (y 2), y 3]
  smooth y _ i := by
    have h : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z k) y := fun k =>
      (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) k).contDiffAt
    fin_cases i
    · exact h 0
    · exact h 1
    · exact (h 2).cos
    · exact h 3
  mapsTo y hy := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2
    have h := Real.sin_sq_add_cos_sq (y 2)
    have hc : Real.cos (y 2) ^ 2 < 1 := by nlinarith
    refine ⟨?_, hc⟩
    have hr := hy.1
    simpa [kerrSigma] using pow_pos hr 2
  det_ne_zero y hy := by
    have hs := Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2
    rw [jacobian_polarAngle, Matrix.det_diagonal, Fin.prod_univ_four]
    simpa using hs.ne'

/-- **Without rotation Kerr's metric is Schwarzschild's**, in Eddington–Finkelstein coordinates
with `f(r) = 1 - 2M/r`. -/
theorem kerrMetric_zero_pullback (M : ℝ) {y : Fin 4 → ℝ} (hy : y ∈ eddingtonDomain) :
    ((kerrMetric M 0).pullback (kerrPolarAngle M)).toFun y
      = eddingtonMatrix (fun r => 1 - 2 * M / r) y := by
  have hs := Real.sin_pos_of_pos_of_lt_pi hy.2.1 hy.2.2
  have hr : y 1 ≠ 0 := hy.1.ne'
  have hc : 1 - Real.cos (y 2) ^ 2 = Real.sin (y 2) ^ 2 := by
    rw [← Real.sin_sq_add_cos_sq (y 2)]
    ring
  change (jacobian (fun z => ![z 0, z 1, Real.cos (z 2), z 3]) y)ᵀ
      * kerrMatrix M 0 (y 1) (Real.cos (y 2))
      * jacobian (fun z => ![z 0, z 1, Real.cos (z 2), z 3]) y = _
  rw [jacobian_polarAngle, Matrix.diagonal_transpose]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hS : kerrSigma 0 (y 1) (Real.cos (y 2)) = y 1 ^ 2 := by simp [kerrSigma]
  fin_cases i <;> fin_cases j <;> simp [kerrMatrix, eddingtonMatrix, kerrDelta, hS, hc] <;>
    field_simp

end PhysicsMath.Relativity.BlackHoles
