module

public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PhysicsMath.Mathematics.EllipsoidArea
public import PhysicsMath.Mathematics.SphereQuadraticForm

/-!
# The averages of `1/|An|` and `|A⁻ᵀn|` near the unit matrix

For `A = exp H` with a symmetric matrix `H` without trace (the positive definite matrices with
determinant one), up to terms of third order in `H`,

`⟨1/|An|⟩ = 1 - (2/15) tr H²`, `⟨|A⁻ᵀn|⟩ = 1 + (4/15) tr H²`,

uniformly in the direction of `H`. Pure mathematics; no physical assumption is used.

## Main results
- `exists_exp_eq_of_posDef`: a positive definite `P` with `det P = 1` is `exp H`, `tr H = 0`
- `inverseMean_exp_sub_le`, `areaMean_exp_sub_le`
-/

@[expose] public section

open MeasureTheory Set Real Matrix NormedSpace
open scoped Matrix

namespace PhysicsMath.Mathematics

variable {R H : Matrix (Fin 3) (Fin 3) ℝ} {d : Fin 3 → ℝ} {s : ℝ}

/-! ## Rotations -/

/-- The integral over the unit sphere is invariant under orthogonal matrices. -/
theorem integral_sphereMeasure_mulVec (hR : Rᵀ * R = 1) {F : Space3 → ℝ} (hF : Measurable F) :
    ∫ n, F (R *ᵥ n) ∂sphereMeasure 3 = ∫ n, F n ∂sphereMeasure 3 := by
  let f : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x => WithLp.toLp 2 (R *ᵥ WithLp.ofLp x)
      map_add' := fun x y => by simp [mulVec_add]
      map_smul' := fun c x => by simp [mulVec_smul] }
  have hf : ∀ x y : EuclideanSpace ℝ (Fin 3), inner ℝ (f x) (f y) = inner ℝ x y := by
    intro x y
    have h := dotProduct_eq_inner (R *ᵥ WithLp.ofLp x) (R *ᵥ WithLp.ofLp y)
    have h' := dotProduct_eq_inner (WithLp.ofLp x) (WithLp.ofLp y)
    simp only [WithLp.toLp_ofLp] at h h'
    change inner ℝ (WithLp.toLp 2 (R *ᵥ WithLp.ofLp x))
      (WithLp.toLp 2 (R *ᵥ WithLp.ofLp y)) = _
    rw [← h, ← h', dotProduct_mulVec, vecMul_mulVec, hR, vecMul_one]
  let L := (f.isometryOfInner hf).toLinearIsometryEquiv rfl
  have hL : ∀ n, isometryMap L n = R *ᵥ n := fun n => rfl
  have h := measurePreserving_isometryMap_sphereMeasure L
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]
  simp only [hL]

theorem radius_mulVec_of_orthogonal (hR : Rᵀ * R = 1) (v : Space3) :
    radius (R *ᵥ v) = radius v := by
  have h : radiusSq (R *ᵥ v) = radiusSq v := by
    rw [radiusSq_eq_dotProduct, radiusSq_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec, hR,
      vecMul_one]
  rw [radius, radius, h]

theorem inverseMean_conj (hR : Rᵀ * R = 1) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    inverseMean (R * D * Rᵀ) = inverseMean D := by
  have hR' : (Rᵀ)ᵀ * Rᵀ = 1 := by
    rw [transpose_transpose]
    exact mul_eq_one_comm.1 hR
  rw [inverseMean, inverseMean, ← integral_sphereMeasure_mulVec hR'
    (measurable_inv_radius_mulVec D)]
  congr 2
  funext n
  rw [← mulVec_mulVec, ← mulVec_mulVec, radius_mulVec_of_orthogonal hR]

theorem areaMean_conj (hR : Rᵀ * R = 1) (D : Matrix (Fin 3) (Fin 3) ℝ) :
    areaMean (R * D * Rᵀ) = areaMean D := by
  have h1 : R * Rᵀ = 1 := mul_eq_one_comm.1 hR
  have hR' : (Rᵀ)ᵀ * Rᵀ = 1 := by rwa [transpose_transpose]
  have hinv : (R * D * Rᵀ)⁻¹ = R * D⁻¹ * Rᵀ := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv h1, inv_eq_left_inv hR,
      ← Matrix.mul_assoc]
  have hm : Measurable fun n : Space3 => radius (D⁻¹ᵀ *ᵥ n) :=
    measurable_radius_three.comp
      (Continuous.matrix_mulVec continuous_const continuous_id).measurable
  rw [areaMean, areaMean, hinv, ← integral_sphereMeasure_mulVec hR' hm]
  congr 2
  funext n
  rw [transpose_mul, transpose_mul, transpose_transpose, ← mulVec_mulVec, ← mulVec_mulVec,
    radius_mulVec_of_orthogonal hR]

/-! ## The exponential -/

theorem exp_orthogonal_conj_diagonal (hR : Rᵀ * R = 1) (d : Fin 3 → ℝ) :
    exp (R * diagonal d * Rᵀ) = R * diagonal (fun i => Real.exp (d i)) * Rᵀ := by
  have hinv : R⁻¹ = Rᵀ := inv_eq_left_inv hR
  have hu : IsUnit R := IsUnit.of_mul_eq_one_right _ hR
  have h := Matrix.exp_conj R (diagonal d) hu
  rw [hinv] at h
  rw [h, Matrix.exp_diagonal]
  congr 3
  funext i
  rw [Pi.exp_def, Real.exp_eq_exp_ℝ]

private theorem abs_log_le {p : ℝ} (hp : |p - 1| ≤ 1 / 2) : |Real.log p| ≤ 2 * |p - 1| := by
  have h := abs_le.1 hp
  have hp0 : 0 < p := by linarith
  have h1 := Real.log_le_sub_one_of_pos hp0
  have h2 := Real.one_sub_inv_le_log_of_pos hp0
  have h3 : -(2 * |p - 1|) ≤ 1 - p⁻¹ := by
    have e : 1 - p⁻¹ = (p - 1) / p := by field_simp
    rw [e, le_div_iff₀ hp0]
    have h4 := neg_abs_le (p - 1)
    have h5 := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ p by linarith) (abs_nonneg (p - 1))
    linarith
  have h6 := le_abs_self (p - 1)
  have h7 := abs_nonneg (p - 1)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem frobeniusSq_conj_diagonal (hR : Rᵀ * R = 1) (d : Fin 3 → ℝ) :
    frobeniusSq (R * diagonal d * Rᵀ) = ∑ i, d i ^ 2 := by
  have h : ∀ M : Matrix (Fin 3) (Fin 3) ℝ, frobeniusSq M = (M * Mᵀ).trace := by
    intro M
    simp only [frobeniusSq, Matrix.trace, diag_apply]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sq]
  have h2 : R * diagonal d * Rᵀ * (R * diagonal d * Rᵀ)ᵀ
      = R * diagonal (fun k => d k ^ 2) * Rᵀ := by
    simp only [transpose_mul, transpose_transpose, diagonal_transpose]
    have : R * diagonal d * Rᵀ * (R * (diagonal d * Rᵀ))
        = R * diagonal d * (Rᵀ * R) * diagonal d * Rᵀ := by
      simp only [Matrix.mul_assoc]
    rw [this, hR, Matrix.mul_one, Matrix.mul_assoc R, diagonal_mul_diagonal]
    simp only [sq]
  rw [h, h2, trace_mul_cycle, hR, Matrix.one_mul, trace_diagonal]

/-- A positive definite matrix with determinant one is the exponential of a symmetric matrix
without trace, which is small if the matrix is close to one. -/
theorem exists_exp_eq_of_posDef {P : Matrix (Fin 3) (Fin 3) ℝ} (hP : P.PosDef) (hdet : P.det = 1) :
    ∃ H : Matrix (Fin 3) (Fin 3) ℝ, H.IsSymm ∧ H.trace = 0 ∧ exp H = P ∧
      (frobeniusSq (P - 1) ≤ 1 / 4 → frobeniusSq H ≤ 4 * frobeniusSq (P - 1)) := by
  have hsymm : P.IsSymm := by
    have h := hP.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  obtain ⟨R, p, hR, hRdet, hPR⟩ := exists_rotation_diagonal hsymm
  have hD : Rᵀ * P * R = diagonal p := by
    rw [hPR]
    simp only [Matrix.mul_assoc]
    rw [hR, Matrix.mul_one, ← Matrix.mul_assoc, hR, Matrix.one_mul]
  have hp : ∀ i, 0 < p i := by
    have hinj : Function.Injective R.mulVec :=
      mulVec_injective_iff_isUnit.2 (IsUnit.of_mul_eq_one_right _ hR)
    have h := hP.conjTranspose_mul_mul_same hinj
    rw [conjTranspose_eq_transpose_of_trivial, hD] at h
    exact posDef_diagonal_iff.1 h
  refine ⟨R * diagonal (fun i => Real.log (p i)) * Rᵀ, ?_, ?_, ?_, ?_⟩
  · simp only [IsSymm, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  · rw [trace_mul_cycle, hR, Matrix.one_mul, trace_diagonal,
      ← Real.log_prod fun i _ => (hp i).ne']
    have h : ∏ i, p i = 1 := by
      rw [← det_diagonal, ← hD, det_mul, det_mul, det_transpose, hRdet, hdet, one_mul, one_mul]
    rw [h, Real.log_one]
  · rw [exp_orthogonal_conj_diagonal hR, hPR]
    simp only [Real.exp_log (hp _)]
  · intro hsmall
    have h1 : P - 1 = R * diagonal (fun i => p i - 1) * Rᵀ := by
      have e : diagonal (fun i => p i - 1) = diagonal p - 1 := by
        rw [← diagonal_one, diagonal_sub]
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, mul_eq_one_comm.1 hR, ← hPR]
    rw [h1, frobeniusSq_conj_diagonal hR] at hsmall ⊢
    rw [frobeniusSq_conj_diagonal hR, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi : (p i - 1) ^ 2 ≤ 1 / 4 :=
      (Finset.single_le_sum (fun k _ => sq_nonneg (p k - 1)) (Finset.mem_univ i)).trans hsmall
    have h2 : |p i - 1| ≤ 1 / 2 := abs_le_of_sq_le_sq (by linarith) (by norm_num)
    have h3 := pow_le_pow_left₀ (abs_nonneg _) (abs_log_le h2) 2
    rw [sq_abs, mul_pow, sq_abs] at h3
    linarith

/-! ## The expansion -/

private theorem abs_sqrt_one_add_sub_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |√(1 + u) - (1 + u / 2 - u ^ 2 / 8)| ≤ |u| ^ 3 ∧
      |(√(1 + u))⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8)| ≤ 3 * |u| ^ 3 := by
  have hu' := abs_le.1 hu
  have h1 : 0 < 1 + u := by linarith
  set w := √(1 + u) with hw
  have hw2 : w ^ 2 = 1 + u := sq_sqrt h1.le
  have hw0 : 0 ≤ w := sqrt_nonneg _
  have hlo : 7 / 10 ≤ w := by nlinarith
  have hhi : w ≤ 5 / 4 := by nlinarith
  have hwp : 0 < w := by linarith
  have hu2 : u = w ^ 2 - 1 := by linarith
  have hv : |w - 1| ≤ |u| := by
    have e : u = (w - 1) * (w + 1) := by rw [hu2]; ring
    rw [e, abs_mul, abs_of_pos (show 0 < w + 1 by linarith)]
    exact le_mul_of_one_le_right (abs_nonneg _) (by linarith)
  have hv3 : |w - 1| ^ 3 ≤ |u| ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hv 3
  constructor
  · have e : w - (1 + u / 2 - u ^ 2 / 8) = (w - 1) ^ 3 * ((w + 3) / 8) := by rw [hu2]; ring
    rw [e, abs_mul, abs_pow, abs_of_pos (show 0 < (w + 3) / 8 by linarith)]
    refine (mul_le_mul_of_nonneg_left (show (w + 3) / 8 ≤ 1 by linarith)
      (by positivity)).trans ?_
    rwa [mul_one]
  · have e : w⁻¹ - (1 - u / 2 + 3 * u ^ 2 / 8)
        = -((w - 1) ^ 3 * ((3 * w ^ 2 + 9 * w + 8) / (8 * w))) := by
      rw [hu2]
      field_simp
      ring
    have hq : (3 * w ^ 2 + 9 * w + 8) / (8 * w) ≤ 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    rw [e, abs_neg, abs_mul, abs_pow,
      abs_of_pos (show 0 < (3 * w ^ 2 + 9 * w + 8) / (8 * w) by positivity)]
    exact (mul_le_mul hv3 hq (by positivity) (by positivity)).trans_eq (mul_comm _ _)

private theorem abs_exp_two_mul_sub_le {x : ℝ} (hx : |x| ≤ s) (hs : s ≤ 1 / 8) :
    |Real.exp x ^ 2 - (1 + 2 * x + 2 * x ^ 2)| ≤ 2 * s ^ 3 := by
  have h2 : |2 * x| ≤ 1 := by
    rw [abs_mul, abs_two]
    linarith
  have h := Real.exp_bound h2 (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, (2 * x) ^ m / (m.factorial : ℝ) = 1 + 2 * x + 2 * x ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
    push_cast
    ring
  rw [e, abs_mul, abs_two] at h
  have e2 : Real.exp x ^ 2 = Real.exp (2 * x) := by
    rw [two_mul, Real.exp_add, sq]
  rw [e2]
  refine h.trans ?_
  have h3 : |x| ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hx 3
  have h4 : (0 : ℝ) ≤ |x| ^ 3 := by positivity
  norm_num [Nat.factorial]
  linarith

/-- The pointwise expansion on the unit sphere. -/
private theorem abs_radius_diagonal_exp_sub_le {n : Space3} (hn : n ⬝ᵥ n = 1)
    (hd : ∀ i, |d i| ≤ s) (hs : s ≤ 1 / 8) :
    |radius (diagonal (fun i => Real.exp (d i)) *ᵥ n)
        - (1 + (∑ i, d i * n i ^ 2) + (∑ i, d i ^ 2 * n i ^ 2)
          - (∑ i, d i * n i ^ 2) ^ 2 / 2)| ≤ 90 * s ^ 3 ∧
      |(radius (diagonal (fun i => Real.exp (d i)) *ᵥ n))⁻¹
        - (1 - (∑ i, d i * n i ^ 2) - (∑ i, d i ^ 2 * n i ^ 2)
          + 3 * (∑ i, d i * n i ^ 2) ^ 2 / 2)| ≤ 90 * s ^ 3 := by
  have hs0 : 0 ≤ s := (abs_nonneg _).trans (hd 0)
  have hsum : ∑ i, n i ^ 2 = 1 := by
    rw [← hn]
    simp only [dotProduct, sq]
  have hw : ∀ f : Fin 3 → ℝ, ∀ c, (∀ i, |f i| ≤ c) → |∑ i, f i * n i ^ 2| ≤ c := by
    intro f c h
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∑ i, |f i * n i ^ 2| ≤ ∑ i, c * n i ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n i))]
      exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
    rwa [← Finset.mul_sum, hsum, mul_one] at h1
  set a := ∑ i, d i * n i ^ 2 with ha
  set b := ∑ i, d i ^ 2 * n i ^ 2 with hb
  set r := ∑ i, (Real.exp (d i) ^ 2 - (1 + 2 * d i + 2 * d i ^ 2)) * n i ^ 2 with hr
  have haa : |a| ≤ s := hw _ _ hd
  have hbb : |b| ≤ s ^ 2 := hw _ _ fun i => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hd i) 2
  have hrr : |r| ≤ 2 * s ^ 3 := hw _ _ fun i => abs_exp_two_mul_sub_le (hd i) hs
  set u := 2 * a + 2 * b + r with hu
  have hrad : radius (diagonal (fun i => Real.exp (d i)) *ᵥ n) = √(1 + u) := by
    have h : radiusSq (diagonal (fun i => Real.exp (d i)) *ᵥ n) = 1 + u := by
      rw [Fin.sum_univ_three] at hsum
      rw [hu, ha, hb, hr]
      simp only [radiusSq, mulVec_diagonal, Fin.sum_univ_three]
      linear_combination hsum
    rw [radius, h]
  have hs2 : s ^ 2 ≤ s / 8 := by
    have h := mul_le_mul_of_nonneg_left hs hs0
    linear_combination h
  have hs3 : s ^ 3 ≤ s ^ 2 / 8 := by
    have h := mul_le_mul_of_nonneg_left hs (sq_nonneg s)
    linear_combination h
  have hdiff : |u - 2 * a| ≤ 3 * s ^ 2 := by
    have e : u - 2 * a = 2 * b + r := by rw [hu]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_two]
    linarith [sq_nonneg s]
  have huu : |u| ≤ 3 * s := by
    have h := abs_add_le (u - 2 * a) (2 * a)
    rw [sub_add_cancel, abs_mul, abs_two] at h
    linarith
  obtain ⟨h1, h2⟩ := abs_sqrt_one_add_sub_le (huu.trans (by linarith))
  have hu3 : |u| ^ 3 ≤ 27 * s ^ 3 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) huu 3).trans_eq ?_
    ring
  have hsq : |u ^ 2 - 4 * a ^ 2| ≤ 15 * s ^ 3 := by
    have e : u ^ 2 - 4 * a ^ 2 = (u - 2 * a) * (u + 2 * a) := by ring
    have h : |u + 2 * a| ≤ 5 * s := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_two]
      linarith
    rw [e, abs_mul]
    refine (mul_le_mul hdiff h (abs_nonneg _) (by positivity)).trans_eq ?_
    ring
  have hsq' := abs_le.1 hsq
  have hr' := abs_le.1 hrr
  have h1' := abs_le.1 h1
  have h2' := abs_le.1 h2
  have hs30 : 0 ≤ s ^ 3 := pow_nonneg hs0 3
  rw [hrad]
  constructor
  · have e : 1 + u / 2 - u ^ 2 / 8
        = 1 + a + b - a ^ 2 / 2 + (r / 2 - (u ^ 2 - 4 * a ^ 2) / 8) := by rw [hu]; ring
    rw [abs_le]
    constructor <;> linarith
  · have e : 1 - u / 2 + 3 * u ^ 2 / 8
        = 1 - a - b + 3 * a ^ 2 / 2 + (3 * (u ^ 2 - 4 * a ^ 2) / 8 - r / 2) := by rw [hu]; ring
    rw [abs_le]
    constructor <;> linarith

/-! ## The averages -/

/-- The average over the sphere of a polynomial `1 + p a + q b + c a²`. -/
private theorem integral_expansion (hd : ∑ i, d i = 0) (p q c : ℝ) :
    Integrable (fun n : Space3 => 1 + p * (∑ i, d i * n i ^ 2) + q * (∑ i, d i ^ 2 * n i ^ 2)
      + c * (∑ i, d i * n i ^ 2) ^ 2) (sphereMeasure 3) ∧
    ∫ n, (1 + p * (∑ i, d i * n i ^ 2) + q * (∑ i, d i ^ 2 * n i ^ 2)
      + c * (∑ i, d i * n i ^ 2) ^ 2) ∂sphereMeasure 3
      = 4 * π * (1 + (q / 3 + 2 * c / 15) * ∑ i, d i ^ 2) := by
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have hq : ∀ (e : Fin 3 → ℝ) (n : Space3),
      ∑ i, e i * n i ^ 2 = quadraticForm (diagonal e) n := by
    intro e n
    simp only [quadraticForm, Fin.sum_univ_three, diagonal_apply, Fin.reduceEq, ite_true,
      ite_false, zero_mul, add_zero, zero_add, sq]
  have hc : ∀ e : Fin 3 → ℝ, Continuous fun n : Space3 => ∑ i, e i * n i ^ 2 := fun e => by
    fun_prop
  have i1 : Integrable (fun n : Space3 => p * ∑ i, d i * n i ^ 2) (sphereMeasure 3) :=
    (integrable_sphereMeasure_of_continuous (hc d)).const_mul p
  have i2 : Integrable (fun n : Space3 => q * ∑ i, d i ^ 2 * n i ^ 2) (sphereMeasure 3) :=
    (integrable_sphereMeasure_of_continuous (hc _)).const_mul q
  have i3 : Integrable (fun n : Space3 => c * (∑ i, d i * n i ^ 2) ^ 2) (sphereMeasure 3) :=
    (integrable_sphereMeasure_of_continuous ((hc d).pow 2)).const_mul c
  have i0 : Integrable (fun _ : Space3 => (1 : ℝ)) (sphereMeasure 3) := integrable_const _
  refine ⟨((i0.add i1).add i2).add i3, ?_⟩
  have i01 : Integrable (fun n : Space3 => 1 + p * ∑ i, d i * n i ^ 2) (sphereMeasure 3) :=
    i0.add i1
  have i012 : Integrable (fun n : Space3 => 1 + p * (∑ i, d i * n i ^ 2)
      + q * ∑ i, d i ^ 2 * n i ^ 2) (sphereMeasure 3) := i01.add i2
  rw [integral_add i012 i3, integral_add i01 i2, integral_add i0 i1,
    integral_const, sphereMeasure_three_real_univ, integral_const_mul, integral_const_mul,
    integral_const_mul]
  simp only [hq]
  rw [integral_quadraticForm, integral_quadraticForm, integral_quadraticForm_sq
    (isSymm_diagonal d)]
  have h1 : frobeniusSq (diagonal d) = ∑ i, d i ^ 2 := by
    simp [frobeniusSq, Fin.sum_univ_three, diagonal_apply]
  rw [h1, trace_diagonal, trace_diagonal, hd, smul_eq_mul]
  ring

private theorem abs_mean_sub_le {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) {C G : ℝ}
    (h : ∀ᵐ n ∂sphereMeasure 3, |f n - g n| ≤ C) (hG : ∫ n, g n ∂sphereMeasure 3 = 4 * π * G) :
    |(4 * π)⁻¹ * (∫ n, f n ∂sphereMeasure 3) - G| ≤ C := by
  have : IsFiniteMeasure (sphereMeasure 3) :=
    ⟨by rw [sphereMeasure_three_univ]; exact ENNReal.ofReal_lt_top⟩
  have h4 : (0 : ℝ) < 4 * π := by positivity
  have e : (4 * π)⁻¹ * (∫ n, f n ∂sphereMeasure 3) - G
      = (4 * π)⁻¹ * ∫ n, (f n - g n) ∂sphereMeasure 3 := by
    rw [integral_sub hf hg, hG, mul_sub, inv_mul_cancel_left₀ h4.ne']
  have hb := norm_integral_le_of_norm_le_const (μ := sphereMeasure 3) (C := C)
    (f := fun n => f n - g n) h
  rw [sphereMeasure_three_real_univ, Real.norm_eq_abs] at hb
  rw [e, abs_mul, abs_of_pos (inv_pos.2 h4), inv_mul_le_iff₀ h4, mul_comm]
  exact hb

private theorem means_diagonal_exp (hd0 : ∑ i, d i = 0) (hd : ∀ i, |d i| ≤ s) (hs : s ≤ 1 / 8) :
    |inverseMean (diagonal fun i => Real.exp (d i)) - (1 - 2 / 15 * ∑ i, d i ^ 2)|
        ≤ 90 * s ^ 3 ∧
      |areaMean (diagonal fun i => Real.exp (d i)) - (1 + 4 / 15 * ∑ i, d i ^ 2)|
        ≤ 90 * s ^ 3 := by
  constructor
  · obtain ⟨hi, hv⟩ := integral_expansion hd0 (-1) (-1) (3 / 2)
    refine abs_mean_sub_le (integrable_inv_radius_mulVec_sphere ?_) hi ?_ ?_
    · rw [det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => (Real.exp_pos _).ne'
    · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      refine le_of_eq_of_le ?_ (abs_radius_diagonal_exp_sub_le hn hd hs).2
      congr 1
      ring
    · rw [hv]
      ring
  · have hinv : (diagonal fun i => Real.exp (d i))⁻¹ᵀ
        = diagonal fun i => Real.exp ((-d) i) := by
      have h : (diagonal fun i => Real.exp (d i))⁻¹ = diagonal fun i => Real.exp ((-d) i) := by
        refine inv_eq_right_inv ?_
        rw [diagonal_mul_diagonal, ← diagonal_one]
        congr 1
        funext i
        rw [Pi.neg_apply, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [h, diagonal_transpose]
    have hd0' : ∑ i, (-d) i = 0 := by simp [hd0]
    obtain ⟨hi, hv⟩ := integral_expansion hd0' 1 1 (-(1 / 2))
    have hc : Continuous fun n : Space3 => radius (diagonal (fun i => Real.exp ((-d) i)) *ᵥ n) := by
      have h : Continuous fun n : Space3 => diagonal (fun i => Real.exp ((-d) i)) *ᵥ n :=
        Continuous.matrix_mulVec continuous_const continuous_id
      unfold radius radiusSq
      fun_prop
    rw [areaMean, hinv]
    refine abs_mean_sub_le (integrable_sphereMeasure_of_continuous hc) hi ?_ ?_
    · filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn
      refine le_of_eq_of_le ?_ (abs_radius_diagonal_exp_sub_le (d := -d) hn
        (fun i => by rw [Pi.neg_apply, abs_neg]; exact hd i) hs).1
      congr 1
      ring
    · rw [hv]
      simp only [Pi.neg_apply, neg_sq]
      ring

/-- A symmetric matrix without trace in a frame in which it is diagonal. -/
private theorem exists_frame (hH : H.IsSymm) (htr : H.trace = 0) :
    ∃ (R : Matrix (Fin 3) (Fin 3) ℝ) (d : Fin 3 → ℝ), Rᵀ * R = 1 ∧ ∑ i, d i = 0 ∧
      (∀ i, |d i| ≤ √(frobeniusSq H)) ∧ frobeniusSq H = ∑ i, d i ^ 2 ∧
      exp H = R * diagonal (fun i => Real.exp (d i)) * Rᵀ := by
  obtain ⟨R, d, hR, -, hd⟩ := exists_rotation_diagonal hH
  have hsum : ∑ i, d i = 0 := by
    rw [hd, trace_mul_cycle, hR, Matrix.one_mul, trace_diagonal] at htr
    exact htr
  have hfr : frobeniusSq H = ∑ i, d i ^ 2 := by rw [hd, frobeniusSq_conj_diagonal hR]
  refine ⟨R, d, hR, hsum, fun i => ?_, hfr, by rw [hd, exp_orthogonal_conj_diagonal hR]⟩
  refine abs_le_sqrt ?_
  rw [hfr]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (d k)) (Finset.mem_univ i)

/-- **The average of `1/|exp(H) n|`** is `1 - (2/15) tr H²` up to third order. -/
theorem inverseMean_exp_sub_le (hH : H.IsSymm) (htr : H.trace = 0)
    (hs : frobeniusSq H ≤ 1 / 64) :
    |inverseMean (exp H) - (1 - 2 / 15 * frobeniusSq H)| ≤ 90 * √(frobeniusSq H) ^ 3 := by
  obtain ⟨R, d, hR, hsum, hd, hfr, he⟩ := exists_frame hH htr
  have h8 : √(frobeniusSq H) ≤ 1 / 8 := (sqrt_le_left (by norm_num)).2 (by linarith)
  rw [he, inverseMean_conj hR]
  have h := (means_diagonal_exp hsum hd h8).1
  rwa [← hfr] at h

/-- **The average of `|exp(H)⁻ᵀ n|`** is `1 + (4/15) tr H²` up to third order. -/
theorem areaMean_exp_sub_le (hH : H.IsSymm) (htr : H.trace = 0)
    (hs : frobeniusSq H ≤ 1 / 64) :
    |areaMean (exp H) - (1 + 4 / 15 * frobeniusSq H)| ≤ 90 * √(frobeniusSq H) ^ 3 := by
  obtain ⟨R, d, hR, hsum, hd, hfr, he⟩ := exists_frame hH htr
  have h8 : √(frobeniusSq H) ≤ 1 / 8 := (sqrt_le_left (by norm_num)).2 (by linarith)
  rw [he, areaMean_conj hR]
  have h := (means_diagonal_exp hsum hd h8).2
  rwa [← hfr] at h

theorem det_exp_of_isSymm (hH : H.IsSymm) (htr : H.trace = 0) : (exp H).det = 1 := by
  obtain ⟨R, d, hR, hsum, -, -, he⟩ := exists_frame hH htr
  rw [he, det_mul, det_mul, det_diagonal, ← Real.exp_sum, hsum, Real.exp_zero, mul_one, ← det_mul,
    mul_eq_one_comm.1 hR, det_one]

end PhysicsMath.Mathematics
