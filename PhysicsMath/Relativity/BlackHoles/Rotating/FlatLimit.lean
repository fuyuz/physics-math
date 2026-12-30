module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import PhysicsMath.Mathematics.PseudoRiemannian.CoordinateChange
public import PhysicsMath.Relativity.BlackHoles.Rotating.Metric
public import PhysicsMath.Relativity.General.Examples.Minkowski

/-!
# Kerr's metric without mass is flat space in spheroidal coordinates

For `M = 0` the change of coordinates `t = v - r`, `x = √(1 - u²) (r cos φ - a sin φ)`,
`y = √(1 - u²) (r sin φ + a cos φ)`, `z = r u` turns Minkowski's metric into Kerr's metric. So
`x² + y² = (r² + a²)(1 - u²)`: the surfaces of constant `r` are spheroids, and `r = 0` is the disc
of radius `|a|` in the plane `z = 0`.

## Physical assumptions
None beyond the metric.

## Main definitions
- `kerrSpheroidal`: the change of coordinates

## Main results
- `kerrMetric_zero_mass`: it turns Minkowski's metric into Kerr's metric with `M = 0`
- `kerrSpheroidal_sq_add_sq`

## References
- R. P. Kerr, *Gravitational field of a spinning mass as an example of algebraically special
  metrics*, Phys. Rev. Lett. 11, 237 (1963), doi 10.1103/PhysRevLett.11.237
-/

@[expose] public section

open scoped ContDiff Matrix
open PhysicsMath.Mathematics PhysicsMath.Mathematics.PseudoRiemannian
open PhysicsMath.Relativity.General PhysicsMath.SpaceTime.Minkowski

namespace PhysicsMath.Relativity.BlackHoles

variable {a : ℝ} {y : Fin 4 → ℝ}

/-- The Cartesian coordinates `(t, x, y, z)` as functions of `(v, r, u, φ)`. -/
noncomputable def kerrSpheroidalMap (a : ℝ) (y : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![y 0 - y 1, √(1 - y 2 ^ 2) * (y 1 * Real.cos (y 3) - a * Real.sin (y 3)),
    √(1 - y 2 ^ 2) * (y 1 * Real.sin (y 3) + a * Real.cos (y 3)), y 1 * y 2]

/-- `x² + y² = (r² + a²)(1 - u²)`. -/
theorem kerrSpheroidal_sq_add_sq (hu : y 2 ^ 2 ≤ 1) :
    kerrSpheroidalMap a y 1 ^ 2 + kerrSpheroidalMap a y 2 ^ 2
      = (y 1 ^ 2 + a ^ 2) * (1 - y 2 ^ 2) := by
  have hq : √(1 - y 2 ^ 2) ^ 2 = 1 - y 2 ^ 2 := Real.sq_sqrt (sub_nonneg.2 hu)
  simp only [kerrSpheroidalMap, Matrix.cons_val_one, Matrix.cons_val, Matrix.cons_val_zero]
  linear_combination (y 1 ^ 2 + a ^ 2) * hq
    + √(1 - y 2 ^ 2) ^ 2 * (y 1 ^ 2 + a ^ 2) * Real.sin_sq_add_cos_sq (y 3)

theorem contDiffAt_kerrSpheroidalMap (hu : y 2 ^ 2 < 1) (i : Fin 4) :
    ContDiffAt ℝ ∞ (fun z => kerrSpheroidalMap a z i) y := by
  have h : ∀ k : Fin 4, ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => z k) y := fun k =>
    (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) k).contDiffAt
  have hq : ContDiffAt ℝ ∞ (fun z : Fin 4 → ℝ => √(1 - z 2 ^ 2)) y :=
    (contDiffAt_const.sub ((h 2).pow 2)).sqrt (sub_pos.2 hu).ne'
  fin_cases i
  · exact (h 0).sub (h 1)
  · exact hq.mul (((h 1).mul (h 3).cos).sub (contDiffAt_const.mul (h 3).sin))
  · exact hq.mul (((h 1).mul (h 3).sin).add (contDiffAt_const.mul (h 3).cos))
  · exact (h 1).mul (h 2)

private theorem jacobian_kerrSpheroidalMap (hu : y 2 ^ 2 < 1) :
    let q := √(1 - y 2 ^ 2)
    let c := Real.cos (y 3)
    let s := Real.sin (y 3)
    jacobian (kerrSpheroidalMap a) y
      = !![1, -1, 0, 0;
          0, q * c, -(y 2 / q) * (y 1 * c - a * s), q * (-(y 1 * s) - a * c);
          0, q * s, -(y 2 / q) * (y 1 * s + a * c), q * (y 1 * c - a * s);
          0, y 2, y 1, 0] := by
  intro q c s
  have h : ∀ k : Fin 4, HasFDerivAt (fun z : Fin 4 → ℝ => z k)
      (ContinuousLinearMap.proj (R := ℝ) k) y := fun k => hasFDerivAt_apply k y
  have hq0 : (1 - y 2 ^ 2) ≠ 0 := (sub_pos.2 hu).ne'
  have hq : HasFDerivAt (fun z : Fin 4 → ℝ => √(1 - z 2 ^ 2))
      ((-(y 2 / q)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 2) y := by
    refine ((((h 2).pow 2).const_sub 1).sqrt hq0).congr_fderiv ?_
    ext v
    simp [q]
    ring
  have h0 := (h 0).fun_sub (h 1)
  have h1 := hq.fun_mul (((h 1).fun_mul (h 3).cos).fun_sub ((h 3).sin.const_mul a))
  have h2 := hq.fun_mul (((h 1).fun_mul (h 3).sin).fun_add ((h 3).cos.const_mul a))
  have h3 := (h 1).fun_mul (h 2)
  ext i j
  fin_cases i
  · change fderiv ℝ (fun z : Fin 4 → ℝ => z 0 - z 1) y (Pi.single j 1) = _
    rw [h0.fderiv]
    fin_cases j <;> simp
  · change fderiv ℝ (fun z : Fin 4 → ℝ =>
      √(1 - z 2 ^ 2) * (z 1 * Real.cos (z 3) - a * Real.sin (z 3))) y (Pi.single j 1) = _
    rw [h1.fderiv]
    fin_cases j <;> simp [q, c, s]
    ring
  · change fderiv ℝ (fun z : Fin 4 → ℝ =>
      √(1 - z 2 ^ 2) * (z 1 * Real.sin (z 3) + a * Real.cos (z 3))) y (Pi.single j 1) = _
    rw [h2.fderiv]
    fin_cases j <;> simp [q, c, s]
    all_goals ring
  · change fderiv ℝ (fun z : Fin 4 → ℝ => z 1 * z 2) y (Pi.single j 1) = _
    rw [h3.fderiv]
    fin_cases j <;> simp

/-- The pulled back metric of Minkowski spacetime is Kerr's metric without mass. -/
private theorem transpose_jacobian_mul (hS : kerrSigma a (y 1) (y 2) ≠ 0) (hu : y 2 ^ 2 < 1) :
    (jacobian (kerrSpheroidalMap a) y)ᵀ * minkowskiMetric.toFun (kerrSpheroidalMap a y)
        * jacobian (kerrSpheroidalMap a) y = kerrMatrix 0 a (y 1) (y 2) := by
  have hη : minkowskiMetric.toFun (kerrSpheroidalMap a y)
      = !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, -1] := by
    ext i j
    change Matrix.diagonal metricSign i j = _
    fin_cases i <;> fin_cases j <;> simp [metricSign]
  have hs : 0 < 1 - y 2 ^ 2 := sub_pos.2 hu
  have hq0 : √(1 - y 2 ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hq : √(1 - y 2 ^ 2) ^ 2 = 1 - y 2 ^ 2 := Real.sq_sqrt hs.le
  have hcs := Real.sin_sq_add_cos_sq (y 3)
  rw [jacobian_kerrSpheroidalMap hu, hη]
  set q := √(1 - y 2 ^ 2) with hqdef
  set c := Real.cos (y 3)
  set s := Real.sin (y 3)
  have hu2 : y 2 ^ 2 = 1 - q ^ 2 := by linear_combination hq
  have hs2 : s ^ 2 = 1 - c ^ 2 := by linear_combination hcs
  unfold kerrSigma at hS
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta, ← hq] <;>
    field_simp <;> ring_nf <;> simp only [hu2, hs2] <;> ring

/-- **The change to spheroidal coordinates**, defined where Kerr's chart is. -/
noncomputable def kerrSpheroidal (a : ℝ) : minkowskiMetric.CoordChange where
  domain := kerrDomain a
  isOpen_domain := isOpen_kerrDomain a
  toFun := kerrSpheroidalMap a
  smooth _ hy i := contDiffAt_kerrSpheroidalMap hy.2 i
  mapsTo _ _ := Set.mem_univ _
  det_ne_zero y hy h0 := by
    have h := congrArg Matrix.det (transpose_jacobian_mul hy.1.ne' hy.2)
    rw [Matrix.det_mul, h0, mul_zero, det_kerrMatrix hy.1.ne' (sub_pos.2 hy.2).ne'] at h
    exact pow_ne_zero 2 hy.1.ne' (neg_eq_zero.1 h.symm)

/-- **Kerr's metric without mass is Minkowski's** in spheroidal coordinates. -/
theorem kerrMetric_zero_mass (hy : y ∈ kerrDomain a) :
    (minkowskiMetric.pullback (kerrSpheroidal a)).toFun y = (kerrMetric 0 a).toFun y :=
  transpose_jacobian_mul hy.1.ne' hy.2

end PhysicsMath.Relativity.BlackHoles
