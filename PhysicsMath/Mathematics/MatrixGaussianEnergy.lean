module

public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Completing the square for a quadratic energy on `ℝⁿ`

For a symmetric matrix `Ω` and a real function `ψ` of `n` variables,
`∫ Σ_j (∂_j ψ + κ (Ωx)_j ψ)² = ∫ |∇ψ|² + κ² ∫ |Ωx|² ψ² - κ tr Ω ∫ ψ²`.
The left side vanishes for the Gaussian `e^{-κ x·Ωx/2}`.

## Main definitions
- `linForm Ω j x`: `(Ωx)_j`
- `IsFiniteEnergy ψ`: `ψ` is differentiable and `ψ`, `∂_j ψ`, `x_j ψ` are square integrable
- `matrixGaussian κ Ω`

## Main results
- `integral_sum_sq_eq`: the identity
- `isFiniteEnergy_matrixGaussian`, `partialDeriv_matrixGaussian`
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace PhysicsMath.Mathematics

variable {n : ℕ}

local notation "Eₙ" => EuclideanSpace ℝ (Fin n)

/-- The `j`-th component `(Ωx)_j`. -/
def linForm (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) (x : Eₙ) : ℝ := ∑ k, Ω j k * x k

/-- The partial derivative `∂_j ψ`. -/
noncomputable def coordDeriv (ψ : Eₙ → ℝ) (j : Fin n) (x : Eₙ) : ℝ :=
  fderiv ℝ ψ x (EuclideanSpace.single j 1)

/-- A real function for which `∫ |∇ψ|²`, `∫ |x|² ψ²` and `∫ ψ²` exist. -/
structure IsFiniteEnergy (ψ : Eₙ → ℝ) : Prop where
  differentiable : Differentiable ℝ ψ
  memLp : MemLp ψ 2
  memLp_deriv : ∀ j, MemLp (coordDeriv ψ j) 2
  memLp_mul : ∀ j, MemLp (fun x => x j * ψ x) 2

theorem IsFiniteEnergy.memLp_linForm {ψ : Eₙ → ℝ} (h : IsFiniteEnergy ψ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) : MemLp (fun x => linForm Ω j x * ψ x) 2 := by
  have e : (fun x => linForm Ω j x * ψ x) = fun x => ∑ k, Ω j k * (x k * ψ x) := by
    funext x
    rw [linForm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact memLp_finsetSum _ fun k _ => (h.memLp_mul k).const_mul _

private theorem coordDeriv_linForm (Ω : Matrix (Fin n) (Fin n) ℝ) (j i : Fin n) (x : Eₙ) :
    HasFDerivAt (linForm Ω j) (∑ k, Ω j k • EuclideanSpace.proj (𝕜 := ℝ) k) x
      ∧ (∑ k, Ω j k • EuclideanSpace.proj (𝕜 := ℝ) k) (EuclideanSpace.single i 1) = Ω j i := by
  constructor
  · exact HasFDerivAt.fun_sum fun k _ =>
      (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.const_mul (Ω j k)
  · simp [sum_apply, EuclideanSpace.single]

/-- Integration by parts: `∫ (Ωx)_j ψ ∂_j ψ = -(Ω_jj/2) ∫ ψ²`. -/
private theorem integral_cross {ψ : Eₙ → ℝ} (h : IsFiniteEnergy ψ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) (j : Fin n) :
    ∫ x, coordDeriv ψ j x * (linForm Ω j x * ψ x) = -(Ω j j / 2) * ∫ x, ψ x ^ 2 := by
  have hsq : Integrable fun x => ψ x ^ 2 := h.memLp.integrable_sq
  have hcross : Integrable fun x => coordDeriv ψ j x * (linForm Ω j x * ψ x) :=
    (h.memLp_deriv j).integrable_mul (h.memLp_linForm Ω j)
  have hd : ∀ x, fderiv ℝ (fun y => ψ y ^ 2) x (EuclideanSpace.single j 1)
      = 2 * ψ x * coordDeriv ψ j x := fun x => by
    rw [((h.differentiable x).hasFDerivAt.pow 2).fderiv]
    simp [coordDeriv, two_mul]
  have hl : ∀ x, fderiv ℝ (linForm Ω j) x (EuclideanSpace.single j 1) = Ω j j := fun x => by
    obtain ⟨h1, h2⟩ := coordDeriv_linForm Ω j j x
    rw [h1.fderiv, h2]
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := linForm Ω j) (g := fun y => ψ y ^ 2) (v := EuclideanSpace.single j 1)
    (by simp only [hl]; exact hsq.const_mul _)
    (by
      simp only [hd]
      refine (hcross.const_mul 2).congr (Filter.Eventually.of_forall fun x => ?_)
      ring)
    (by
      refine ((h.memLp_linForm Ω j).integrable_mul h.memLp).congr
        (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]
      ring)
    (fun x _ => (coordDeriv_linForm Ω j j x).1.differentiableAt)
    (fun x _ => (h.differentiable x).pow 2)
  simp only [hd, hl] at h1
  rw [integral_const_mul] at h1
  have e : ∫ x, linForm Ω j x * (2 * ψ x * coordDeriv ψ j x)
      = 2 * ∫ x, coordDeriv ψ j x * (linForm Ω j x * ψ x) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  rw [e] at h1
  linear_combination h1 / 2

/-- **Completing the square**:
`∫ Σ (∂_j ψ + κ (Ωx)_j ψ)² = ∫ |∇ψ|² + κ² ∫ |Ωx|² ψ² - κ tr Ω ∫ ψ²`. -/
theorem integral_sum_sq_eq {ψ : Eₙ → ℝ} (h : IsFiniteEnergy ψ) (κ : ℝ)
    (Ω : Matrix (Fin n) (Fin n) ℝ) :
    ∫ x, ∑ j, (coordDeriv ψ j x + κ * (linForm Ω j x * ψ x)) ^ 2
      = (∫ x, ∑ j, coordDeriv ψ j x ^ 2) + κ ^ 2 * (∫ x, ∑ j, (linForm Ω j x * ψ x) ^ 2)
        - κ * Ω.trace * ∫ x, ψ x ^ 2 := by
  have h1 : ∀ j,
    Integrable fun x => coordDeriv ψ j x ^ 2 := fun j => (h.memLp_deriv j).integrable_sq
  have h2 : ∀ j, Integrable fun x => (linForm Ω j x * ψ x) ^ 2 := fun j =>
    (h.memLp_linForm Ω j).integrable_sq
  have h3 : ∀ j, Integrable fun x => coordDeriv ψ j x * (linForm Ω j x * ψ x) := fun j =>
    (h.memLp_deriv j).integrable_mul (h.memLp_linForm Ω j)
  have e : ∀ j, ∫ x, (coordDeriv ψ j x + κ * (linForm Ω j x * ψ x)) ^ 2
      = (∫ x, coordDeriv ψ j x ^ 2) + κ ^ 2 * (∫ x, (linForm Ω j x * ψ x) ^ 2)
        - κ * Ω j j * ∫ x, ψ x ^ 2 := by
    intro j
    have e' : ∀ x, (coordDeriv ψ j x + κ * (linForm Ω j x * ψ x)) ^ 2
        = coordDeriv ψ j x ^ 2 + κ ^ 2 * (linForm Ω j x * ψ x) ^ 2
          + 2 * κ * (coordDeriv ψ j x * (linForm Ω j x * ψ x)) := fun x => by ring
    have h12 : Integrable fun x => coordDeriv ψ j x ^ 2 + κ ^ 2 * (linForm Ω j x * ψ x) ^ 2 :=
      (h1 j).add ((h2 j).const_mul _)
    simp only [e']
    rw [integral_add h12 ((h3 j).const_mul _), integral_add (h1 j) ((h2 j).const_mul _),
      integral_const_mul, integral_const_mul, integral_cross h]
    ring
  have h4 : ∀ j, Integrable fun x => (coordDeriv ψ j x + κ * (linForm Ω j x * ψ x)) ^ 2 := fun j =>
    ((h.memLp_deriv j).add ((h.memLp_linForm Ω j).const_mul κ)).integrable_sq
  rw [integral_finsetSum _ fun j _ => h4 j, integral_finsetSum _ fun j _ => h1 j,
    integral_finsetSum _ fun j _ => h2 j, Matrix.trace, Finset.mul_sum, Finset.mul_sum,
    Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => e j

/-- The Gaussian `e^{-κ x·Ωx/2}`. -/
noncomputable def matrixGaussian (κ : ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) (x : Eₙ) : ℝ :=
  Real.exp (-(κ / 2) * ∑ j, x j * linForm Ω j x)

private theorem hasFDerivAt_matrixGaussian (κ : ℝ) (Ω : Matrix (Fin n) (Fin n) ℝ) (x : Eₙ) :
    HasFDerivAt (matrixGaussian κ Ω) (matrixGaussian κ Ω x • (-(κ / 2)) •
      ∑ j, (x j • (∑ k, Ω j k • EuclideanSpace.proj (𝕜 := ℝ) k)
        + linForm Ω j x • EuclideanSpace.proj (𝕜 := ℝ) j)) x := by
  refine HasFDerivAt.exp (HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun j _ => ?_) _)
  exact (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.mul (coordDeriv_linForm Ω j j x).1

/-- `∂_i` of the Gaussian is `-κ (Ωx)_i` times the Gaussian, for a symmetric matrix. -/
theorem coordDeriv_matrixGaussian (κ : ℝ) {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.IsSymm)
    (i : Fin n) (x : Eₙ) :
    coordDeriv (matrixGaussian κ Ω) i x = -κ * (linForm Ω i x * matrixGaussian κ Ω x) := by
  have h : ∑ j, (x j * Ω j i + linForm Ω j x * (EuclideanSpace.single i (1 : ℝ) : Eₙ) j)
      = 2 * linForm Ω i x := by
    rw [Finset.sum_add_distrib, two_mul]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by rw [hΩ.apply i j, mul_comm]
    · simp [PiLp.single_apply]
  rw [coordDeriv, (hasFDerivAt_matrixGaussian κ Ω x).fderiv]
  simp only [smul_apply, sum_apply,
    add_apply, smul_eq_mul]
  have h' : ∀ j, ∑ k, Ω j k * (EuclideanSpace.single i (1 : ℝ) : Eₙ) k = Ω j i := fun j => by
    simp [PiLp.single_apply]
  simp only [PiLp.proj_apply, h']
  rw [h]
  ring

private theorem integrable_sq_mul_exp {b : ℝ} (hb : 0 < b) (k : ℕ) (hk : k ≤ 1) :
    Integrable fun x : Eₙ => (‖x‖ ^ 2) ^ k * Real.exp (-b * ‖x‖ ^ 2) := by
  have hg : ∀ c : ℝ, 0 < c → Integrable fun x : Eₙ => Real.exp (-c * ‖x‖ ^ 2) := by
    intro c hc
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Eₙ) (b := (c : ℂ))
      (by simpa using hc) 0 0).norm
    refine h.congr (Filter.Eventually.of_forall fun x => ?_)
    simp [Complex.norm_exp, ← Complex.ofReal_pow]
  interval_cases k
  · simpa using hg b hb
  refine ((hg (b / 2) (half_pos hb)).const_mul (2 / b)).mono' (by fun_prop)
    (Filter.Eventually.of_forall fun x => ?_)
  rw [pow_one, Real.norm_of_nonneg (by positivity)]
  have h1 : b / 2 * ‖x‖ ^ 2 ≤ Real.exp (b / 2 * ‖x‖ ^ 2) := by
    linarith [Real.add_one_le_exp (b / 2 * ‖x‖ ^ 2)]
  have h2 : Real.exp (-(b / 2) * ‖x‖ ^ 2)
      = Real.exp (b / 2 * ‖x‖ ^ 2) * Real.exp (-b * ‖x‖ ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [h2, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have h3 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 2 / b by positivity)
  have h4 : 2 / b * (b / 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp
  rwa [h4] at h3

/-- The Gaussian of a positive matrix has a finite energy. -/
theorem isFiniteEnergy_matrixGaussian {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam)
    {Ω : Matrix (Fin n) (Fin n) ℝ} (hΩ : Ω.IsSymm)
    (hpos : ∀ x : Eₙ, lam * ‖x‖ ^ 2 ≤ ∑ j, x j * linForm Ω j x) :
    IsFiniteEnergy (matrixGaussian κ Ω) := by
  have hdiff : Differentiable ℝ (matrixGaussian κ Ω) := fun x =>
    (hasFDerivAt_matrixGaussian κ Ω x).differentiableAt
  have hcont := hdiff.continuous
  have hbound : ∀ x : Eₙ, matrixGaussian κ Ω x ^ 2 ≤ Real.exp (-(κ * lam) * ‖x‖ ^ 2) := by
    intro x
    rw [matrixGaussian, ← Real.exp_natCast_mul]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (hpos x) hκ.le
    push_cast
    linear_combination this
  have hmul : ∀ j : Fin n, MemLp (fun x : Eₙ => x j * matrixGaussian κ Ω x) 2 := by
    intro j
    have hm : Continuous fun x : Eₙ => x j * matrixGaussian κ Ω x :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.mul hcont
    rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
    refine (integrable_sq_mul_exp (mul_pos hκ hlam) 1 le_rfl).mono'
      (hm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), mul_pow, pow_one]
    refine mul_le_mul ?_ (hbound x) (sq_nonneg _) (sq_nonneg _)
    have h := PiLp.norm_apply_le x j
    rw [← sq_abs (x j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hmem : MemLp (matrixGaussian κ Ω) 2 := by
    rw [memLp_two_iff_integrable_sq hcont.aestronglyMeasurable]
    refine (integrable_sq_mul_exp (mul_pos hκ hlam) 0 zero_le_one).mono'
      (hcont.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), pow_zero, one_mul]
    exact hbound x
  refine ⟨hdiff, hmem, fun j => ?_, hmul⟩
  have e : coordDeriv (matrixGaussian κ Ω) j
      = fun x => ∑ k, (-κ * Ω j k) * (x k * matrixGaussian κ Ω x) := by
    funext x
    rw [coordDeriv_matrixGaussian κ hΩ, linForm, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e]
  exact memLp_finsetSum _ fun k _ => (hmul k).const_mul _

end PhysicsMath.Mathematics
