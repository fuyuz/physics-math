module

public import Mathlib.Analysis.Calculus.FDeriv.Norm
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import PhysicsMath.Mathematics.MatrixGaussianEnergy

/-!
# The field of an oscillating dipole at an imaginary frequency

At the imaginary frequency `iu` the electric field of a dipole is given by the tensor

`G = (u² e^(-ur)/4πr) [(1 + 1/ur + 1/u²r²) δ_ij - (1 + 3/ur + 3/u²r²) r̂_i r̂_j]`.

Up to the sign it is `(∂_i∂_j - u² δ_ij) e^(-ur)/4πr`, and
`tr G² = (e^(-2ur)/8π² r⁶) (x⁴ + 2x³ + 5x² + 6x + 3)` with `x = ur`. The last formula stays
finite for `u = 0`, where it is the field of a static dipole.

## Physical assumptions
None; this is the mathematics of the Green function of Maxwell's equations. Heaviside–Lorentz
units with `ħ = c = 1`. That `G` is the field of a dipole is not derived here.

## Main definitions
- `yukawaWave`, `dipolePropagator`, `dipoleTrace`

## Main results
- `dipolePropagator_eq_hessian`: **`G = -(∂_i∂_j - u² δ_ij) e^(-ur)/4πr`**
- `trace_dipolePropagator_sq`: **`tr G²`**

## References
- H. B. G. Casimir, D. Polder, *The Influence of Retardation on the London-van der Waals Forces*,
  Phys. Rev. **73**, 360 (1948)
-/

@[expose] public section

namespace PhysicsMath.AtomicPhysics.Molecules

open Real Matrix Filter PhysicsMath.Mathematics
open scoped Topology RealInnerProductSpace

/-- The wave `e^(-u|x|)/(4π|x|)`. -/
noncomputable def yukawaWave (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  exp (-(u * ‖x‖)) / (4 * π * ‖x‖)

/-- **The tensor of the field of a dipole** at the imaginary frequency `iu`, at the point `x`. -/
noncomputable def dipolePropagator (u : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  .of fun i j => u ^ 2 * yukawaWave u x
    * ((1 + 1 / (u * ‖x‖) + 1 / (u * ‖x‖) ^ 2) * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
      - (1 + 3 / (u * ‖x‖) + 3 / (u * ‖x‖) ^ 2) * (x i * x j / ‖x‖ ^ 2))

/-- `tr G²` as a function of `u` and of the distance `r`:
`(e^(-2ur)/8π² r⁶) P(ur)`, `P(x) = x⁴ + 2x³ + 5x² + 6x + 3`. -/
noncomputable def dipoleTrace (u r : ℝ) : ℝ :=
  exp (-(2 * (u * r)))
    * ((u * r) ^ 4 + 2 * (u * r) ^ 3 + 5 * (u * r) ^ 2 + 6 * (u * r) + 3)
    / (8 * π ^ 2 * r ^ 6)

private theorem hasFDerivAt_norm_coord {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.sqrt (pow_ne_zero 2 hr)
  simp only [sqrt_sq (norm_nonneg _)] at h
  refine h.congr_fderiv ?_
  ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Pi.mul_apply, Pi.ofNat_apply]
  field_simp

/-- The derivative of a radial function `φ(|x|)` in the direction of the `j`-th axis. -/
private theorem hasFDerivAt_radial {φ : ℝ → ℝ} {φ' : ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (hφ : HasDerivAt φ φ' ‖x‖) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => φ ‖y‖)
      (φ' • ‖x‖⁻¹ • innerSL ℝ x) x :=
  hφ.comp_hasFDerivAt x (hasFDerivAt_norm_coord hx)

private theorem coordDeriv_yukawaWave (u : ℝ) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0)
    (j : Fin 3) :
    coordDeriv (yukawaWave u) j x
      = -(exp (-(u * ‖x‖)) * (u * ‖x‖ + 1) / (4 * π * ‖x‖ ^ 3)) * x j := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hφ : HasDerivAt (fun r => exp (-(u * r)) / (4 * π * r))
      (-(exp (-(u * ‖x‖)) * (u * ‖x‖ + 1) / (4 * π * ‖x‖ ^ 2))) ‖x‖ := by
    have h := (((hasDerivAt_id ‖x‖).const_mul u).neg.exp).div
      ((hasDerivAt_id ‖x‖).const_mul (4 * π)) (mul_ne_zero (by positivity) hr)
    refine h.congr_deriv ?_
    have := pi_ne_zero
    simp only [id_eq, Pi.neg_apply]
    field_simp
    ring
  have h := (hasFDerivAt_radial hx hφ).fderiv
  rw [coordDeriv, show yukawaWave u = fun y => exp (-(u * ‖y‖)) / (4 * π * ‖y‖) from rfl, h]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  field_simp

private theorem coordDeriv_coordDeriv_yukawaWave (u : ℝ) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (i j : Fin 3) :
    coordDeriv (fun y => coordDeriv (yukawaWave u) j y) i x
      = exp (-(u * ‖x‖)) * ((u * ‖x‖) ^ 2 + 3 * (u * ‖x‖) + 3) / (4 * π * ‖x‖ ^ 5)
          * (x i * x j)
        - exp (-(u * ‖x‖)) * (u * ‖x‖ + 1) / (4 * π * ‖x‖ ^ 3)
          * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  set φ : ℝ → ℝ := fun r => -(exp (-(u * r)) * (u * r + 1) / (4 * π * r ^ 3)) with hφd
  have hφ : HasDerivAt φ
      (exp (-(u * ‖x‖)) * ((u * ‖x‖) ^ 2 + 3 * (u * ‖x‖) + 3) / (4 * π * ‖x‖ ^ 4)) ‖x‖ := by
    have h := ((((((hasDerivAt_id ‖x‖).const_mul u).neg.exp).mul
      (((hasDerivAt_id ‖x‖).const_mul u).add_const 1)).div
      ((hasDerivAt_pow 3 ‖x‖).const_mul (4 * π))
        (mul_ne_zero (by positivity) (pow_ne_zero 3 hr))).neg)
    refine h.congr_deriv ?_
    have := pi_ne_zero
    simp only [id_eq, Pi.neg_apply, Pi.mul_apply, Nat.cast_ofNat]
    field_simp
    ring
  have hev : (fun y => coordDeriv (yukawaWave u) j y) =ᶠ[𝓝 x] fun y => φ ‖y‖ * y j := by
    filter_upwards [isOpen_ne.mem_nhds hx] with y hy
    exact coordDeriv_yukawaWave u hy j
  have hj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj (𝕜 := ℝ) j) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt
  have h := (hasFDerivAt_radial hx hφ).mul hj
  rw [coordDeriv, hev.fderiv_eq]
  rw [show (fun y : EuclideanSpace ℝ (Fin 3) => φ ‖y‖ * y j)
      = (fun y => φ ‖y‖) * fun y => y j from rfl, h.fderiv]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, innerSL_apply_apply,
    smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, one_mul, PiLp.proj_apply,
    PiLp.single_apply, hφd, Matrix.one_apply, eq_comm (a := j)]
  split_ifs <;> field_simp <;> ring

/-- **The tensor is the Hessian of the wave**: `G_ij = -(∂_i∂_j - u² δ_ij) e^(-ur)/4πr`. -/
theorem dipolePropagator_eq_hessian {u : ℝ} (hu : u ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) (i j : Fin 3) :
    dipolePropagator u x i j
      = -(coordDeriv (fun y => coordDeriv (yukawaWave u) j y) i x
        - u ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * yukawaWave u x) := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have := pi_ne_zero
  rw [coordDeriv_coordDeriv_yukawaWave u hx, dipolePropagator, of_apply, yukawaWave]
  field_simp
  ring

/-- **The trace of the square of the tensor**, `tr G²`. -/
theorem trace_dipolePropagator_sq {u : ℝ} (hu : u ≠ 0) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ≠ 0) :
    (dipolePropagator u x * dipolePropagator u x).trace = dipoleTrace u ‖x‖ := by
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h2 : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hexp : exp (-(2 * (u * ‖x‖))) = exp (-(u * ‖x‖)) ^ 2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  -- the trace for any `A δ - B x x`
  have key : ∀ A B : ℝ, ∑ i, ∑ k, (A * (1 : Matrix (Fin 3) (Fin 3) ℝ) i k - B * (x i * x k))
      * (A * (1 : Matrix (Fin 3) (Fin 3) ℝ) k i - B * (x k * x i))
        = 3 * A ^ 2 - 2 * A * B * ‖x‖ ^ 2 + B ^ 2 * (‖x‖ ^ 2) ^ 2 := by
    intro A B
    rw [h2]
    simp [Fin.sum_univ_three]
    ring
  set c := u ^ 2 * yukawaWave u x with hc
  set A := c * (1 + 1 / (u * ‖x‖) + 1 / (u * ‖x‖) ^ 2) with hA
  set B := c * (1 + 3 / (u * ‖x‖) + 3 / (u * ‖x‖) ^ 2) / ‖x‖ ^ 2 with hB
  have hG : ∀ i k, dipolePropagator u x i k
      = A * (1 : Matrix (Fin 3) (Fin 3) ℝ) i k - B * (x i * x k) := by
    intro i k
    rw [dipolePropagator, of_apply, ← hc, hA, hB]
    ring
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hG]
  rw [key, hA, hB, hc, yukawaWave, dipoleTrace, hexp]
  have := pi_ne_zero
  field_simp
  ring

end PhysicsMath.AtomicPhysics.Molecules
