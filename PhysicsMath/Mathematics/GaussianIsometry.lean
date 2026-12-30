module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# Linear maps that preserve standard Gaussian variables

A linear map whose adjoint is an isometry takes a standard Gaussian vector to a standard Gaussian
vector: this covers the rotations and the projections onto orthonormal directions. Pure
probability theory; no physical assumption is used.

## Main results
- `stdGaussian_map_of_norm_adjoint`
- `map_mulVec_stdGaussianPi`: `A g` is standard Gaussian if `A Aᵀ = 1`
- `integral_comp_mulVec_stdGaussianPi`: invariance under orthogonal matrices
- `integral_eval_mul_eval_stdGaussianPi`: `E g_k g_l = δ_kl`
- `realifyMatrix_mul_transpose`: a unitary matrix is orthogonal on the real and imaginary parts
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp Finset
open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- A linear map whose adjoint is an isometry preserves the standard Gaussian distribution. -/
theorem stdGaussian_map_of_norm_adjoint {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (L : E →L[ℝ] F) (h : ∀ y, ‖ContinuousLinearMap.adjoint L y‖ = ‖y‖) :
    (stdGaussian E).map L = stdGaussian F := by
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have e : charFun ((stdGaussian E).map L) t
      = charFun (stdGaussian E) (ContinuousLinearMap.adjoint L t) := by
    rw [charFun_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    simp only [ContinuousLinearMap.adjoint_inner_right]
  rw [e, charFun_stdGaussian, charFun_stdGaussian, h]

variable {κ μ : Type*} [Fintype κ] [Fintype μ]

/-- **`A g` is a standard Gaussian vector** if the rows of `A` are orthonormal. -/
theorem map_mulVec_stdGaussianPi [DecidableEq μ] {A : Matrix μ κ ℝ} (hA : A * Aᵀ = 1) :
    (stdGaussianPi κ).map (fun g => A *ᵥ g) = stdGaussianPi μ := by
  classical
  set L : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ μ :=
    LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) with hL
  have hadj : ∀ y, ‖ContinuousLinearMap.adjoint L y‖ = ‖y‖ := by
    intro y
    have h1 : ContinuousLinearMap.adjoint L y = toLp 2 (Aᵀ *ᵥ ofLp y) := by
      rw [hL, ← LinearMap.adjoint_toContinuousLinearMap, LinearMap.coe_toContinuousLinearMap',
        ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, conjTranspose_eq_transpose_of_trivial]
      rfl
    rw [h1, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    simp only [sq]
    change (Aᵀ *ᵥ ofLp y) ⬝ᵥ (Aᵀ *ᵥ ofLp y) = ofLp y ⬝ᵥ ofLp y
    rw [mulVec_transpose, ← dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hA,
      one_mulVec]
  have h := stdGaussian_map_of_norm_adjoint L hadj
  rw [← map_pi_eq_stdGaussian, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)] at h
  have h' := congrArg (Measure.map (ofLp (p := 2))) h
  rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop)
    (by fun_prop)] at h'
  have e2 : ofLp ∘ toLp 2 = (id : (μ → ℝ) → μ → ℝ) := funext fun _ => rfl
  have e1 : ofLp ∘ (L ∘ toLp 2) = fun g : κ → ℝ => A *ᵥ g := funext fun _ => rfl
  rwa [e1, e2, Measure.map_id] at h'

/-- **Standard Gaussian variables have no preferred direction**: an orthogonal matrix does not
change the average of any function of them. -/
theorem integral_comp_mulVec_stdGaussianPi [DecidableEq κ] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Matrix κ κ ℝ} (hA : A * Aᵀ = 1) (f : (κ → ℝ) → E) :
    ∫ g, f (A *ᵥ g) ∂stdGaussianPi κ = ∫ g, f g ∂stdGaussianPi κ := by
  have hA' : Aᵀ * A = 1 := mul_eq_one_comm.1 hA
  let e : (κ → ℝ) ≃ᵐ (κ → ℝ) :=
    { toFun := fun g => A *ᵥ g
      invFun := fun g => Aᵀ *ᵥ g
      left_inv := fun g => by simp [mulVec_mulVec, hA']
      right_inv := fun g => by simp [mulVec_mulVec, hA]
      measurable_toFun := by
        change Measurable fun g : κ → ℝ => A *ᵥ g
        exact (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin A)).measurable
      measurable_invFun := by
        change Measurable fun g : κ → ℝ => Aᵀ *ᵥ g
        exact (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin Aᵀ)).measurable }
  have h : MeasurePreserving e (stdGaussianPi κ) (stdGaussianPi κ) :=
    ⟨e.measurable, map_mulVec_stdGaussianPi hA⟩
  exact h.integral_comp e.measurableEmbedding f

/-- `E g_k = 0`. -/
theorem integral_eval_stdGaussianPi (k : κ) : ∫ g, g k ∂stdGaussianPi κ = 0 := by
  rw [integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1) (f := fun x => x)
    (by fun_prop), integral_id_gaussianReal]

/-- `g_k g_l` is integrable. -/
theorem integrable_eval_mul_eval_stdGaussianPi (k l : κ) :
    Integrable (fun g => g k * g l) (stdGaussianPi κ) :=
  ((HasExponentialGrowth.eval k).mul (HasExponentialGrowth.eval l)).integrable
    (by fun_prop)

/-- `E g_k g_l = δ_kl`. -/
theorem integral_eval_mul_eval_stdGaussianPi [DecidableEq κ] (k l : κ) :
    ∫ g, g k * g l ∂stdGaussianPi κ = if k = l then 1 else 0 := by
  rcases eq_or_ne k l with rfl | h
  · rw [ite_eq_left rfl, integral_comp_eval (μ := fun _ : κ => gaussianReal 0 1)
      (f := fun x => x * x) (by fun_prop)]
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_of_integral_eq_zero aemeasurable_id (by simp)] at h
    simpa [sq] using h
  · rw [ite_eq_right h]
    have h1 : iIndepFun (fun (i : κ) (g : κ → ℝ) => g i) (stdGaussianPi κ) :=
      iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
    rw [(h1.indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_pi_apply k).aestronglyMeasurable
      (measurable_pi_apply l).aestronglyMeasurable,
      integral_eval_stdGaussianPi, zero_mul]

/-! ### Complex coefficients -/

/-- The real matrix that a complex matrix is on the real and imaginary parts. -/
noncomputable def realifyMatrix {n : Type*} (K : Matrix n n ℂ) :
    Matrix (n × Fin 2) (n × Fin 2) ℝ :=
  of fun x y => ![![(K x.1 y.1).re, -(K x.1 y.1).im], ![(K x.1 y.1).im, (K x.1 y.1).re]] x.2 y.2

theorem realifyMatrix_mul_transpose {n : Type*} [Fintype n] [DecidableEq n]
    {K : Matrix n n ℂ} (hK : K * Kᴴ = 1) : realifyMatrix K * (realifyMatrix K)ᵀ = 1 := by
  have h : ∀ a b : n, ∑ c, K a c * conj (K b c) = (1 : Matrix n n ℂ) a b := fun a b => by
    rw [← hK, Matrix.mul_apply]
    rfl
  have hre : ∀ a b : n, ∑ c, ((K a c).re * (K b c).re + (K a c).im * (K b c).im)
      = (1 : Matrix n n ℝ) a b := fun a b => by
    have := congrArg Complex.re (h a b)
    simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, mul_neg,
      sub_neg_eq_add] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  have him : ∀ a b : n, ∑ c, ((K a c).im * (K b c).re - (K a c).re * (K b c).im) = 0 :=
    fun a b => by
      have := congrArg Complex.im (h a b)
      simp only [Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        mul_neg] at this
      have e : ((1 : Matrix n n ℂ) a b).im = 0 := by
        rw [Matrix.one_apply]
        split_ifs <;> simp
      rw [e] at this
      rw [← this]
      exact sum_congr rfl fun c _ => by ring
  ext ⟨a, s⟩ ⟨b, t⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]
  simp only [realifyMatrix, transpose_apply, of_apply, Fin.sum_univ_two, Prod.mk.injEq, ite_and]
  fin_cases s <;> fin_cases t
  all_goals simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_neg, neg_mul, neg_neg, one_ne_zero,
    zero_ne_one, ite_true, ite_false, ite_self]
  · rw [hre, Matrix.one_apply]
  · rw [← neg_eq_zero, ← sum_neg_distrib, ← him a b]
    refine sum_congr rfl fun c _ => by ring
  · rw [← him a b]
    refine sum_congr rfl fun c _ => by ring
  · rw [← Matrix.one_apply, ← hre a b]
    exact sum_congr rfl fun c _ => by ring

/-- The complex vector with the given real and imaginary parts. -/
noncomputable def complexVector {n : Type*} (g : n × Fin 2 → ℝ) : n → ℂ :=
  fun i => g (i, 0) + Complex.I * g (i, 1)

/-- A complex matrix acts on the complex vector as `realifyMatrix` does on its parts. -/
theorem complexVector_realifyMatrix_mulVec {n : Type*} [Fintype n] (K : Matrix n n ℂ)
    (g : n × Fin 2 → ℝ) :
    complexVector (realifyMatrix K *ᵥ g) = K *ᵥ complexVector g := by
  funext i
  simp only [complexVector, mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    realifyMatrix, of_apply, cons_val_zero, cons_val_one, cons_val_fin_one]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  conv_rhs => rw [← Complex.re_add_im (K i k)]
  linear_combination (-((K i k).im : ℂ) * (g (k, 1) : ℂ)) * Complex.I_mul_I

end PhysicsMath.Mathematics
