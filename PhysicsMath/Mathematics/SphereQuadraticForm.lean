module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhysicsMath.Mathematics.RotationDiagonal
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.SphereZonal

/-!
# Quadratic forms on the unit sphere of `ℝ³`

The mean and the mean square of `n·Bn` over the sphere, for a symmetric `3 × 3` matrix `B`, and the
bound `|n·Bn| ≤ (tr B²)^{1/2}`. Pure mathematics; no physical assumption is used.

## Main definitions
- `quadraticForm B n`: `∑ B i j n i n j`
- `frobeniusSq B`: `∑ (B i j)²`

## Main results
- `sq_quadraticForm_le`
- `integral_quadraticForm`: `∫ n·Bn dn = (4π/3) tr B`
- `integral_quadraticForm_sq`: `∫ (n·Bn)² dn = (4π/15) ((tr B)² + 2 tr B²)`
-/

@[expose] public section

open Real MeasureTheory Matrix

namespace PhysicsMath.Mathematics

/-- The quadratic form `n·Bn`. -/
def quadraticForm (B : Matrix (Fin 3) (Fin 3) ℝ) (n : Space3) : ℝ :=
  ∑ i, ∑ j, B i j * (n i * n j)

/-- The square `∑ (B i j)²` of the Frobenius norm; for symmetric `B` it is `tr B²`. -/
def frobeniusSq (B : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ∑ i, ∑ j, B i j ^ 2

theorem frobeniusSq_nonneg (B : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ frobeniusSq B :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobeniusSq_eq_zero {B : Matrix (Fin 3) (Fin 3) ℝ} : frobeniusSq B = 0 ↔ B = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, frobeniusSq]⟩
  ext i j
  have h1 : B i j ^ 2 ≤ frobeniusSq B := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun k => ∑ l, B k l ^ 2)
      (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l => B i l ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)
  rw [h] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))

theorem frobeniusSq_smul (c : ℝ) (B : Matrix (Fin 3) (Fin 3) ℝ) :
    frobeniusSq (c • B) = c ^ 2 * frobeniusSq B := by
  simp only [frobeniusSq, Matrix.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem abs_apply_le_sqrt_frobeniusSq (B : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    |B i j| ≤ √(frobeniusSq B) := by
  refine abs_le_sqrt ?_
  refine le_trans ?_ (Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (Finset.mem_univ i))
  exact Finset.single_le_sum (f := fun l => B i l ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)

@[fun_prop]
theorem continuous_frobeniusSq : Continuous frobeniusSq := by
  unfold frobeniusSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

@[fun_prop]
theorem continuous_quadraticForm (B : Matrix (Fin 3) (Fin 3) ℝ) :
    Continuous (quadraticForm B) := by
  unfold quadraticForm
  fun_prop

theorem quadraticForm_sub (B C : Matrix (Fin 3) (Fin 3) ℝ) (n : Space3) :
    quadraticForm (B - C) n = quadraticForm B n - quadraticForm C n := by
  simp only [quadraticForm, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

@[simp]
theorem quadraticForm_zero (n : Space3) : quadraticForm 0 n = 0 := by simp [quadraticForm]

/-- `(n·Bn)² ≤ tr B²` for a unit vector `n`. -/
theorem sq_quadraticForm_le (B : Matrix (Fin 3) (Fin 3) ℝ) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    quadraticForm B n ^ 2 ≤ frobeniusSq B := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3 × Fin 3))
    (fun p => B p.1 p.2) (fun p => n p.1 * n p.2)
  simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul] at h
  have h1 : ∑ i, n i ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
  rw [h1, mul_one, mul_one] at h
  exact h

theorem abs_quadraticForm_le (B : Matrix (Fin 3) (Fin 3) ℝ) {n : Space3} (hn : n ⬝ᵥ n = 1) :
    |quadraticForm B n| ≤ √(frobeniusSq B) :=
  abs_le_sqrt (sq_quadraticForm_le B hn)

/-- `∫ n·Bn dn = (4π/3) tr B`. -/
theorem integral_quadraticForm (B : Matrix (Fin 3) (Fin 3) ℝ) :
    ∫ n, quadraticForm B n ∂sphereMeasure 3 = 4 * π / 3 * B.trace := by
  unfold quadraticForm
  have h : ∀ i, Integrable (fun n : Space3 => ∑ j, B i j * (n i * n j)) (sphereMeasure 3) :=
    fun i => integrable_finsetSum _ fun j _ => (integrable_sphereMeasure_mul i j).const_mul _
  rw [integral_finsetSum _ fun i _ => h i, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (integrable_sphereMeasure_mul i j).const_mul _]
  simp [integral_const_mul, integral_sphereMeasure_mul, mul_comm, Matrix.diag_apply]

/-- The integral of `(n·a)² (n·e)²` for two unit vectors that are equal or orthogonal. -/
private theorem integral_sq_mul_sq {a e : Space3} (ha : a ⬝ᵥ a = 1) (he : e ⬝ᵥ e = 1) {c : ℝ}
    (hae : a ⬝ᵥ e = c) (hc : c ^ 2 = c) :
    ∫ n, (n ⬝ᵥ a) ^ 2 * (n ⬝ᵥ e) ^ 2 ∂sphereMeasure 3 = 4 * π / 15 * (1 + 2 * c) := by
  rw [integral_sphere_zonal_mul_sq ha e (f := fun z => z ^ 2) (by fun_prop), hae, he, hc]
  have h : ∀ z : ℝ, z ^ 2 * (c * z ^ 2 + (1 - c) * ((1 - z ^ 2) / 2))
      = (1 - c) / 2 * z ^ 2 + (c - (1 - c) / 2) * z ^ 4 := fun z => by ring
  simp only [h]
  rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  · push_cast
    ring
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- `∫ (n·Bn)² dn = (4π/15) ((tr B)² + 2 tr B²)` for a symmetric matrix `B`. -/
theorem integral_quadraticForm_sq {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B.IsSymm) :
    ∫ n, quadraticForm B n ^ 2 ∂sphereMeasure 3
      = 4 * π / 15 * (B.trace ^ 2 + 2 * frobeniusSq B) := by
  obtain ⟨R, d, hR, -, hd⟩ := exists_rotation_diagonal hB
  set e : Fin 3 → Space3 := fun k i => R i k with he
  have horth : ∀ k l, e k ⬝ᵥ e l = if k = l then 1 else 0 := by
    intro k l
    have := congrFun (congrFun hR k) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hBij : ∀ i j, B i j = ∑ k, d k * (e k i * e k j) := by
    intro i j
    rw [hd, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    simp only [e]
    ring
  have hq : ∀ n, quadraticForm B n = ∑ k, d k * (n ⬝ᵥ e k) ^ 2 := by
    intro n
    simp only [quadraticForm, hBij, dotProduct, sq, Fin.sum_univ_three]
    ring
  have htr : B.trace = ∑ k, d k := by
    rw [hd, Matrix.trace_mul_cycle, hR, one_mul, Matrix.trace_diagonal]
  have hnorm : frobeniusSq B = ∑ k, d k ^ 2 := by
    have h : frobeniusSq B = (B * Bᵀ).trace := by
      simp only [frobeniusSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
        Matrix.transpose_apply, sq]
    have h2 : B * Bᵀ = R * Matrix.diagonal (fun k => d k ^ 2) * Rᵀ := by
      rw [hB.eq, hd]
      have : R * diagonal d * Rᵀ * (R * diagonal d * Rᵀ)
          = R * diagonal d * (Rᵀ * R) * diagonal d * Rᵀ := by
        simp only [Matrix.mul_assoc]
      rw [this, hR, Matrix.mul_one, Matrix.mul_assoc R, Matrix.diagonal_mul_diagonal]
      simp only [sq]
    rw [h, h2, Matrix.trace_mul_cycle, hR, one_mul, Matrix.trace_diagonal]
  have hint : ∀ k l, Integrable
      (fun n : Space3 => d k * d l * ((n ⬝ᵥ e k) ^ 2 * (n ⬝ᵥ e l) ^ 2)) (sphereMeasure 3) :=
    fun k l => integrable_sphereMeasure_of_continuous (by unfold dotProduct; fun_prop)
  have hexp : ∀ n : Space3, quadraticForm B n ^ 2
      = ∑ k, ∑ l, d k * d l * ((n ⬝ᵥ e k) ^ 2 * (n ⬝ᵥ e l) ^ 2) := by
    intro n
    rw [hq, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hval : ∀ k l, ∫ n, d k * d l * ((n ⬝ᵥ e k) ^ 2 * (n ⬝ᵥ e l) ^ 2) ∂sphereMeasure 3
      = d k * d l * (4 * π / 15 * (1 + 2 * if k = l then 1 else 0)) := by
    intro k l
    rw [integral_const_mul, integral_sq_mul_sq (by rw [horth, ite_eq_left rfl])
      (by rw [horth, ite_eq_left rfl]) (horth k l) (by split_ifs <;> norm_num)]
  simp only [hexp]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hint k l]
  simp only [integral_finsetSum _ fun l _ => hint _ l, hval]
  rw [htr, hnorm]
  simp only [Fin.sum_univ_three, Fin.reduceEq, ite_true, ite_false]
  ring

end PhysicsMath.Mathematics
