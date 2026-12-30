module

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
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp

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
    rw [(h1.indepFun h).integral_fun_mul_eq_mul_integral (measurable_pi_apply k).aestronglyMeasurable
      (measurable_pi_apply l).aestronglyMeasurable,
      integral_eval_stdGaussianPi, zero_mul]

end PhysicsMath.Mathematics
