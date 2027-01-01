module

public import PhysicsMath.Mathematics.PathSpeed
public import PhysicsMath.Mathematics.PiolaTransforms

/-!
# Radial maps and matrices with a radial and a tangential eigenvalue

For `y ≠ 0` the matrix `a P + b (1 - P)`, with `P = y yᵀ/|y|²` the projection on the radius, has
the eigenvalue `a` along the radius and `b` across it. The radial map `y ↦ g(|y|) y/|y|` has the
Jacobian matrix with `a = g'(|y|)` and `b = g(|y|)/|y|`. Pure analysis; no physical assumption.

## Main definitions
- `radialProj`, `radialMatrix`, `radialMap`

## Main results
- `jacobian_radialMap`, `radialMatrix_mul`, `det_radialMatrix_three`,
  `adjugate_radialMatrix_two`, `adjugate_radialMatrix_three`
-/

@[expose] public section

open Matrix Filter PhysicsMath.Mathematics.PseudoRiemannian
open scoped ContDiff Topology

namespace PhysicsMath.Mathematics

variable {n : ℕ} {y : Fin n → ℝ} {a b c d : ℝ}

/-- The projection `y yᵀ/|y|²` on the radius through `y`. -/
noncomputable def radialProj (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (radiusSq y)⁻¹ • vecMulVec y y

/-- The matrix with the eigenvalue `a` along the radius through `y` and `b` across it. -/
noncomputable def radialMatrix (a b : ℝ) (y : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  a • radialProj y + b • (1 - radialProj y)

/-- The radial map, which takes the sphere of radius `r` to the sphere of radius `g r`. -/
noncomputable def radialMap (g : ℝ → ℝ) (y : Fin n → ℝ) : Fin n → ℝ :=
  (g (radius y) / radius y) • y

theorem radialProj_mul_self (hy : y ≠ 0) : radialProj y * radialProj y = radialProj y := by
  have h : y ⬝ᵥ y = radiusSq y := (radiusSq_eq_dotProduct y).symm
  rw [radialProj, Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, h, vecMulVec_smul,
    smul_smul, smul_smul, inv_mul_cancel_right₀ (radiusSq_pos hy).ne']

theorem transpose_radialMatrix (a b : ℝ) (y : Fin n → ℝ) :
    (radialMatrix a b y)ᵀ = radialMatrix a b y := by
  simp [radialMatrix, radialProj, transpose_vecMulVec]

@[simp]
theorem radialMatrix_self (a : ℝ) (y : Fin n → ℝ) : radialMatrix a a y = a • 1 := by
  rw [radialMatrix, ← smul_add, add_sub_cancel]

theorem radialMatrix_mul (hy : y ≠ 0) (a b c d : ℝ) :
    radialMatrix a b y * radialMatrix c d y = radialMatrix (a * c) (b * d) y := by
  have h := radialProj_mul_self hy
  have h1 : radialProj y * (1 - radialProj y) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  have h2 : (1 - radialProj y) * radialProj y = 0 := by rw [sub_mul, one_mul, h, sub_self]
  have h3 : (1 - radialProj y) * (1 - radialProj y) = 1 - radialProj y := by
    rw [mul_sub, mul_one, h2, sub_zero]
  simp only [radialMatrix, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, h, h1, h2, h3,
    smul_zero, add_zero, zero_add, smul_smul, mul_comm c, mul_comm d]

/-- The action on a vector: `b v + (a - b) (y·v) y/|y|²`. -/
theorem matVec_radialMatrix {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (a b : ℝ)
    (y : Fin n → ℝ) (v : Fin n → V) (i : Fin n) :
    matVec (radialMatrix a b y) v i
      = b • v i + ((a - b) / radiusSq y * y i) • ∑ j, y j • v j := by
  have h : radialMatrix a b y = b • 1 + (a - b) • radialProj y := by
    simp only [radialMatrix, smul_sub, sub_smul]
    abel
  rw [h, matVec_add, matVec_smul, matVec_smul, matVec_one]
  simp only [Pi.add_apply, Pi.smul_apply]
  congr 1
  simp only [matVec, radialProj, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul,
    Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem det_radialMatrix_two {y : Fin 2 → ℝ} (hy : y ≠ 0) (a b : ℝ) :
    (radialMatrix a b y).det = a * b := by
  have h := (radiusSq_pos hy).ne'
  have e : radiusSq y = y 0 ^ 2 + y 1 ^ 2 := by simp [radiusSq, Fin.sum_univ_two]
  rw [det_fin_two]
  simp [radialMatrix, radialProj, vecMulVec_apply]
  field_simp
  rw [e]
  ring

theorem det_radialMatrix_three {y : Fin 3 → ℝ} (hy : y ≠ 0) (a b : ℝ) :
    (radialMatrix a b y).det = a * b ^ 2 := by
  have h := (radiusSq_pos hy).ne'
  have e : radiusSq y = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by simp [radiusSq, Fin.sum_univ_three]
  rw [det_fin_three]
  simp [radialMatrix, radialProj, vecMulVec_apply]
  field_simp
  rw [e]
  ring

/-- A matrix whose product with `M` is `det M` is the adjugate of `M`, if `det M ≠ 0`. -/
private theorem adjugate_eq_of_mul {M N : Matrix (Fin n) (Fin n) ℝ} (h : M.det ≠ 0)
    (hN : M * N = M.det • 1) : M.adjugate = N := by
  have h1 : M.adjugate * (M * N) = M.adjugate * (M.det • 1) := by rw [hN]
  rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul,
    Matrix.mul_one] at h1
  exact (smul_right_injective _ h h1).symm

private theorem continuous_radialMatrix (y : Fin n → ℝ) :
    Continuous fun p : ℝ × ℝ => radialMatrix p.1 p.2 y := by
  unfold radialMatrix
  fun_prop

/-- An identity of matrices in the two eigenvalues holds everywhere if it holds for all nonzero
ones. -/
private theorem adjugate_radialMatrix_of_ne_zero {y : Fin n → ℝ} {f g : ℝ × ℝ → ℝ × ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ a b : ℝ, a ≠ 0 → b ≠ 0 → (radialMatrix (f (a, b)).1 (f (a, b)).2 y).adjugate
      = radialMatrix (g (a, b)).1 (g (a, b)).2 y) (a b : ℝ) :
    (radialMatrix (f (a, b)).1 (f (a, b)).2 y).adjugate
      = radialMatrix (g (a, b)).1 (g (a, b)).2 y :=
  congrFun (Continuous.ext_on ((dense_compl_singleton (0 : ℝ)).prod (dense_compl_singleton 0))
    ((continuous_radialMatrix y).comp hf).matrix_adjugate ((continuous_radialMatrix y).comp hg)
    fun p hp => h p.1 p.2 hp.1 hp.2) (a, b)

theorem adjugate_radialMatrix_two {y : Fin 2 → ℝ} (hy : y ≠ 0) (a b : ℝ) :
    (radialMatrix a b y).adjugate = radialMatrix b a y :=
  adjugate_radialMatrix_of_ne_zero continuous_id continuous_swap (fun a b ha hb => by
    have hd := det_radialMatrix_two hy a b
    simp only [id_eq, Prod.fst_swap, Prod.snd_swap]
    refine adjugate_eq_of_mul (by rw [hd]; exact mul_ne_zero ha hb) ?_
    rw [hd, radialMatrix_mul hy, mul_comm b, radialMatrix_self]) a b

theorem adjugate_radialMatrix_three {y : Fin 3 → ℝ} (hy : y ≠ 0) (a b : ℝ) :
    (radialMatrix a b y).adjugate = radialMatrix (b ^ 2) (a * b) y :=
  adjugate_radialMatrix_of_ne_zero (g := fun p => (p.2 ^ 2, p.1 * p.2)) continuous_id
    (by fun_prop) (fun a b ha hb => by
    have hd := det_radialMatrix_three hy a b
    simp only [id_eq]
    refine adjugate_eq_of_mul (by rw [hd]; exact mul_ne_zero ha (pow_ne_zero 2 hb)) ?_
    rw [hd, radialMatrix_mul hy, show b * (a * b) = a * b ^ 2 by ring, radialMatrix_self]) a b

theorem ne_zero_of_radius_pos (h : 0 < radius y) : y ≠ 0 := by
  rintro rfl
  simp at h

theorem radius_radialMap {g : ℝ → ℝ} (hy : y ≠ 0) (hg : 0 ≤ g (radius y)) :
    radius (radialMap g y) = g (radius y) := by
  have hr := radius_pos hy
  rw [radialMap, radius_smul, abs_of_nonneg (div_nonneg hg hr.le), div_mul_cancel₀ _ hr.ne']

theorem radialProj_radialMap {g : ℝ → ℝ} (hy : y ≠ 0) (hg : 0 < g (radius y)) :
    radialProj (radialMap g y) = radialProj y := by
  have hr := radius_pos hy
  rw [radialProj, radialProj, ← radius_sq (radialMap g y), radius_radialMap hy hg.le,
    ← radius_sq y, radialMap, smul_vecMulVec, vecMulVec_smul, smul_smul, smul_smul]
  congr 1
  field_simp

theorem radialMatrix_radialMap {g : ℝ → ℝ} (hy : y ≠ 0) (hg : 0 < g (radius y)) (a b : ℝ) :
    radialMatrix a b (radialMap g y) = radialMatrix a b y := by
  rw [radialMatrix, radialMatrix, radialProj_radialMap hy hg]

/-- Radial maps whose profiles are inverse to each other at `|y|` undo each other at `y`. -/
theorem radialMap_radialMap {g h : ℝ → ℝ} (hy : y ≠ 0) (hg : 0 < g (radius y))
    (hgh : h (g (radius y)) = radius y) : radialMap h (radialMap g y) = y := by
  have hr := radius_pos hy
  rw [radialMap, radius_radialMap hy hg.le, hgh, radialMap, smul_smul,
    div_mul_div_cancel₀ hg.ne', div_self hr.ne', one_smul]

theorem contDiffAt_radialMap {g : ℝ → ℝ} {m : ℕ∞ω} (hy : y ≠ 0)
    (hg : ContDiffAt ℝ m g (radius y)) : ContDiffAt ℝ m (radialMap g) y :=
  ((hg.comp y (contDiffAt_radius hy)).div (contDiffAt_radius hy) (radius_pos hy).ne').smul
    contDiffAt_id

/-- **The Jacobian matrix of a radial map**: `g'` along the radius and `g/r` across it. -/
theorem jacobian_radialMap {g : ℝ → ℝ} {g' : ℝ} (hy : y ≠ 0) (hg : HasDerivAt g g' (radius y)) :
    jacobian (radialMap g) y = radialMatrix g' (g (radius y) / radius y) y := by
  have hr := radius_pos hy
  have hq := radiusSq_pos hy
  have hrad : HasFDerivAt radius
      ((1 / (2 * radius y)) • fderiv ℝ radiusSq y) y :=
    ((contDiff_radiusSq (n := 1)).differentiable one_ne_zero y).hasFDerivAt.sqrt hq.ne'
  have hφ : HasFDerivAt (fun z : Fin n → ℝ => g (radius z) / radius z)
      (((g' * radius y - g (radius y) * 1) / radius y ^ 2)
        • ((1 / (2 * radius y)) • fderiv ℝ radiusSq y)) y :=
    (hg.div (hasDerivAt_id' (radius y)) hr.ne').comp_hasFDerivAt y hrad
  ext i j
  have hi : HasFDerivAt (fun z : Fin n → ℝ => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) y :=
    hasFDerivAt_apply i y
  have h := (hφ.mul hi).fderiv
  have e : (fun z => radialMap g z i) = (fun z => g (radius z) / radius z) * fun z => z i := rfl
  have hq' : fderiv ℝ radiusSq y (Pi.single j 1) = 2 * y j := partialDeriv_radiusSq j y
  simp only [PseudoRiemannian.jacobian, of_apply, partialDeriv, e, h, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.proj_apply, hq', radialMatrix,
    radialProj, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, vecMulVec_apply,
    Matrix.one_apply, Pi.single_apply, ← radius_sq y]
  split_ifs <;> field_simp <;> ring

end PhysicsMath.Mathematics
