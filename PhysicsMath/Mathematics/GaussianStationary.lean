module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import PhysicsMath.Mathematics.GaussianIntegrationByParts

/-!
# Gaussian laws that are stationary for linear diffusions

Let `g` be a vector of independent standard Gaussian variables and `x = Bg`, with covariance
`C = B Bᵀ`. If `A C + C Aᵀ + 2 diag(d) = 0`, then `E[Df(x)(Ax) + ∑ₐ dₐ ∂ₐ²f(x)] = 0` for every
`C²` function `f` with compact support: the law of `x` is stationary for the linear diffusion with
drift `A x` and diffusion `d`. The law may be degenerate. Pure analysis; no physical assumption is
used.

## Main definitions
- `gaussianLinearLaw B`: the law of `B g`

## Main results
- `map_toLp_gaussianLinearLaw`: it is Mathlib's `multivariateGaussian 0 (B Bᵀ)`
- `integral_mul_gaussianLinearLaw`: the second moments are `B Bᵀ`
- `integral_drift_add_diffusion_gaussianLinearLaw`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ContDiff

namespace PhysicsMath.Mathematics

variable {ι : Type*} [Fintype ι]

/-- The law of `B g` for independent standard Gaussian variables `g`. -/
noncomputable def gaussianLinearLaw (B : Matrix ι ι ℝ) : Measure (ι → ℝ) :=
  (stdGaussianPi ι).map (B *ᵥ ·)

theorem measurable_mulVec_const (B : Matrix ι ι ℝ) : Measurable (B *ᵥ · : (ι → ℝ) → ι → ℝ) :=
  (continuous_const.matrix_mulVec continuous_id).measurable

instance (B : Matrix ι ι ℝ) : IsProbabilityMeasure (gaussianLinearLaw B) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_mulVec_const B).aemeasurable).2 inferInstance

theorem integral_gaussianLinearLaw (B : Matrix ι ι ℝ) {f : (ι → ℝ) → ℝ} (hf : Continuous f) :
    ∫ x, f x ∂gaussianLinearLaw B = ∫ g, f (B *ᵥ g) ∂stdGaussianPi ι :=
  integral_map (measurable_mulVec_const B).aemeasurable hf.aestronglyMeasurable

open scoped Matrix.Norms.L2Operator InnerProductSpace in
/-- The law of `B g` is Mathlib's Gaussian law with mean zero and covariance `B Bᵀ`. -/
theorem map_toLp_gaussianLinearLaw [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (gaussianLinearLaw B).map (WithLp.toLp 2) = multivariateGaussian 0 (B * Bᵀ) := by
  have h : (gaussianLinearLaw B).map (WithLp.toLp 2)
      = (stdGaussian (EuclideanSpace ℝ ι)).map (toEuclideanCLM (𝕜 := ℝ) B) := by
    rw [gaussianLinearLaw, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop)
      (measurable_mulVec_const B), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have hpsd : (B * Bᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose B
  have : IsProbabilityMeasure ((gaussianLinearLaw B).map (WithLp.toLp 2)) := by
    rw [h]
    exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_of_charFun (funext fun t => ?_)
  have hadj : ∀ x, ⟪toEuclideanCLM (𝕜 := ℝ) B x, t⟫_ℝ = ⟪x, toEuclideanCLM (𝕜 := ℝ) Bᵀ t⟫_ℝ := by
    intro x
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose, map_star,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  have hnorm : ‖toEuclideanCLM (𝕜 := ℝ) Bᵀ t‖ ^ 2 = t ⬝ᵥ (B * Bᵀ) *ᵥ t := by
    rw [EuclideanSpace.real_norm_sq_eq, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]
    simp only [dotProduct, ofLp_toEuclideanCLM, sq]
  rw [charFun_multivariateGaussian hpsd, h, charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [hadj]
  rw [← charFun_apply, charFun_stdGaussian, inner_zero_right, ← hnorm]
  push_cast
  ring_nf

private theorem hasExponentialGrowth_of_bounded {F : (ι → ℝ) → ℝ} {C : ℝ}
    (h : ∀ g, ‖F g‖ ≤ C) : HasExponentialGrowth F :=
  HasExponentialGrowth.of_le_add_mul_sum (a := C) (b := 0) ((norm_nonneg _).trans (h 0)) le_rfl
    fun g => by simpa using h g

private theorem hasExponentialGrowth_mulVec (B : Matrix ι ι ℝ) (a : ι) :
    HasExponentialGrowth (fun g => (B *ᵥ g) a) := by
  refine HasExponentialGrowth.of_le_add_mul_sum (a := 0) (b := ∑ k, |B a k|) le_rfl
    (sum_nonneg fun _ _ => abs_nonneg _) fun g => ?_
  rw [zero_add, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right
    (single_le_sum (fun j _ => abs_nonneg (B a j)) (mem_univ k)) (abs_nonneg _)

private theorem integrable_mulVec_mul (B : Matrix ι ι ℝ) (a b : ι) :
    Integrable (fun g => (B *ᵥ g) a * (B *ᵥ g) b) (stdGaussianPi ι) :=
  ((hasExponentialGrowth_mulVec B a).mul (hasExponentialGrowth_mulVec B b)).integrable
    (((measurable_pi_apply a).comp (measurable_mulVec_const B)).mul
      ((measurable_pi_apply b).comp (measurable_mulVec_const B))).aestronglyMeasurable

theorem integrable_mul_gaussianLinearLaw (B : Matrix ι ι ℝ) (a b : ι) :
    Integrable (fun x => x a * x b) (gaussianLinearLaw B) :=
  (integrable_map_measure (by fun_prop : Continuous fun x : ι → ℝ => x a * x b).aestronglyMeasurable
    (measurable_mulVec_const B).aemeasurable).2 (integrable_mulVec_mul B a b)

theorem integrable_norm_sq_gaussianLinearLaw (B : Matrix ι ι ℝ) :
    Integrable (fun x => ‖x‖ ^ 2) (gaussianLinearLaw B) := by
  refine (integrable_finsetSum univ fun a _ => integrable_mul_gaussianLinearLaw B a a).mono'
    (by fun_prop : Continuous fun x : ι → ℝ => ‖x‖ ^ 2).aestronglyMeasurable
    (.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h0 : 0 ≤ ∑ a, x a * x a := sum_nonneg fun a _ => mul_self_nonneg _
  have h : ‖x‖ ≤ √(∑ a, x a * x a) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a => Real.le_sqrt_of_sq_le ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
    exact single_le_sum (fun j _ => mul_self_nonneg (x j)) (mem_univ a)
  exact (pow_le_pow_left₀ (norm_nonneg x) h 2).trans_eq (Real.sq_sqrt h0)

variable [DecidableEq ι]

private theorem hasDerivAt_mulVec_update (B : Matrix ι ι ℝ) (g : ι → ℝ) (k : ι) :
    HasDerivAt (fun t => B *ᵥ Function.update g k t) (B.col k) (g k) := by
  refine hasDerivAt_pi.2 fun a => ?_
  have h : (fun t => (B *ᵥ Function.update g k t) a)
      = fun t => (B *ᵥ g) a + B a k * (t - g k) := by
    funext t
    have hu : Function.update g k t = g + Pi.single k (t - g k) := by
      funext j
      rcases eq_or_ne j k with rfl | hj
      · simp
      · simp [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    rw [hu, mulVec_add, Pi.add_apply, mulVec_single]
    simp
  rw [h]
  simpa [Matrix.col] using
    (((hasDerivAt_id (g k)).sub_const (g k)).const_mul (B a k)).const_add ((B *ᵥ g) a)

/-- Integration by parts for a function of `x = B g`: `E[g_k F(x)] = E[DF(x)(B e_k)]`. -/
private theorem integral_eval_mul_comp (B : Matrix ι ι ℝ) (k : ι) {F : (ι → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) {C C' : ℝ} (h0 : ∀ x, ‖F x‖ ≤ C) (h1 : ∀ x, ‖fderiv ℝ F x‖ ≤ C') :
    ∫ g, g k * F (B *ᵥ g) ∂stdGaussianPi ι
      = ∫ g, fderiv ℝ F (B *ᵥ g) (B.col k) ∂stdGaussianPi ι := by
  have hc : Continuous fun g : ι → ℝ => B *ᵥ g := continuous_const.matrix_mulVec continuous_id
  have hF' := hF.continuous_fderiv one_ne_zero
  refine integral_eval_mul_stdGaussianPi k (hF.continuous.comp hc).measurable
    ((hF'.comp hc).clm_apply continuous_const).measurable
    (hasExponentialGrowth_of_bounded fun g => h0 _)
    (hasExponentialGrowth_of_bounded (C := C' * ‖B.col k‖) fun g => ?_) fun g => ?_
  · exact ((fderiv ℝ F _).le_opNorm _).trans (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _))
  · have hg : Function.update g k (g k) = g := Function.update_eq_self _ _
    have := (hF.differentiable one_ne_zero (B *ᵥ g)).hasFDerivAt.comp_hasDerivAt_of_eq (g k)
      (hasDerivAt_mulVec_update B g k) (by rw [hg])
    exact this

/-- The second moments of `x = B g` are `B Bᵀ`. -/
theorem integral_mul_gaussianLinearLaw (B : Matrix ι ι ℝ) (a b : ι) :
    ∫ x, x a * x b ∂gaussianLinearLaw B = (B * Bᵀ) a b := by
  rw [integral_gaussianLinearLaw B (by fun_prop : Continuous fun x : ι → ℝ => x a * x b),
    Matrix.mul_apply]
  have hk : ∀ k, Integrable (fun g => g k * (B *ᵥ g) b) (stdGaussianPi ι) := fun k =>
    ((HasExponentialGrowth.eval k).mul (hasExponentialGrowth_mulVec B b)).integrable
      ((measurable_pi_apply k).mul
        ((measurable_pi_apply b).comp (measurable_mulVec_const B))).aestronglyMeasurable
  have h1 : ∀ k, ∫ g, g k * (B *ᵥ g) b ∂stdGaussianPi ι = B b k := by
    intro k
    rw [integral_eval_mul_stdGaussianPi k
      (F := fun g => (B *ᵥ g) b) (F' := fun _ => B b k)
      ((measurable_pi_apply b).comp (measurable_mulVec_const B)) measurable_const
      (hasExponentialGrowth_mulVec B b) (.const _) fun g => ?_]
    · simp
    · exact hasDerivAt_pi.1 (hasDerivAt_mulVec_update B g k) b
  calc ∫ g, (B *ᵥ g) a * (B *ᵥ g) b ∂stdGaussianPi ι
      = ∫ g, ∑ k, B a k * (g k * (B *ᵥ g) b) ∂stdGaussianPi ι := by
        refine integral_congr_ae (.of_forall fun g => ?_)
        simp only [← mul_assoc, ← sum_mul]
        rfl
    _ = ∑ k, B a k * Bᵀ k b := by
        rw [integral_finsetSum _ fun k _ => (hk k).const_mul _]
        exact sum_congr rfl fun k _ => by rw [integral_const_mul, h1, transpose_apply]

/-- **A Gaussian law is stationary for a linear diffusion** if its covariance `C = B Bᵀ` solves
`A C + C Aᵀ + 2 diag(d) = 0`. -/
theorem integral_drift_add_diffusion_gaussianLinearLaw (A B : Matrix ι ι ℝ) (d : ι → ℝ)
    (h : A * (B * Bᵀ) + B * Bᵀ * Aᵀ + diagonal (fun a => 2 * d a) = 0) {f : (ι → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hfc : HasCompactSupport f) :
    ∫ x, (fderiv ℝ f x (A *ᵥ x)
      + ∑ a, d a * fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single a 1))
        ∂gaussianLinearLaw B = 0 := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right le_rfl
  set F : ι → (ι → ℝ) → ℝ := fun a x => fderiv ℝ f x (Pi.single a 1) with hF
  set H : ι → ι → (ι → ℝ) → ℝ :=
    fun c a x => fderiv ℝ (fderiv ℝ f) x (Pi.single c 1) (Pi.single a 1) with hH
  have hFd : ∀ a, ContDiff ℝ 1 (F a) := fun a => hf'.clm_apply contDiff_const
  have hFc : ∀ a, HasCompactSupport (F a) := fun a => hfc.fderiv_apply ℝ _
  have hFH : ∀ a c x, fderiv ℝ (F a) x (Pi.single c 1) = H c a x := by
    intro a c x
    have := ((hf'.differentiable one_ne_zero x).hasFDerivAt.clm_apply
      (hasFDerivAt_const (Pi.single a (1 : ℝ) : ι → ℝ) x)).fderiv
    rw [hF, hH, this]
    simp
  have hHc : ∀ c a, Continuous (H c a) := fun c a =>
    ((hf'.continuous_fderiv one_ne_zero).clm_apply continuous_const).clm_apply continuous_const
  have hHs : ∀ c a x, H c a x = H a c x := fun c a x =>
    (hf.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _
  have hHcs : ∀ c a, HasCompactSupport (H c a) := fun c a =>
    ((hfc.fderiv ℝ).fderiv_apply ℝ _).comp_left
      (g := fun L : (ι → ℝ) →L[ℝ] ℝ => L (Pi.single a 1)) rfl
  have hHint : ∀ c a, Integrable (H c a) (gaussianLinearLaw B) := fun c a =>
    (hHc c a).integrable_of_hasCompactSupport (hHcs c a)
  have hexp : ∀ (L : (ι → ℝ) →L[ℝ] ℝ) (w : ι → ℝ), L w = ∑ c, w c * L (Pi.single c 1) := by
    intro L w
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [map_sum]
  -- the drift term
  have hdrift : ∫ x, fderiv ℝ f x (A *ᵥ x) ∂gaussianLinearLaw B
      = ∑ c, ∑ a, (A * (B * Bᵀ)) a c * ∫ x, H c a x ∂gaussianLinearLaw B := by
    have hc : Continuous fun g : ι → ℝ => B *ᵥ g := continuous_const.matrix_mulVec continuous_id
    have hint : ∀ a k, Integrable (fun g => g k * F a (B *ᵥ g)) (stdGaussianPi ι) := by
      intro a k
      obtain ⟨C, hC⟩ := (hFc a).exists_bound_of_continuous (hFd a).continuous
      exact ((HasExponentialGrowth.eval k).mul
        (hasExponentialGrowth_of_bounded fun g => hC _)).integrable
        ((measurable_pi_apply k).mul
          ((hFd a).continuous.comp hc).measurable).aestronglyMeasurable
    have hibp : ∀ a k, ∫ g, g k * F a (B *ᵥ g) ∂stdGaussianPi ι
        = ∑ c, B c k * ∫ x, H c a x ∂gaussianLinearLaw B := by
      intro a k
      obtain ⟨C, hC⟩ := (hFc a).exists_bound_of_continuous (hFd a).continuous
      obtain ⟨C', hC'⟩ := ((hFc a).fderiv ℝ).exists_bound_of_continuous
        ((hFd a).continuous_fderiv one_ne_zero)
      rw [integral_eval_mul_comp B k (hFd a) hC hC']
      have : ∀ g, fderiv ℝ (F a) (B *ᵥ g) (B.col k) = ∑ c, B c k * H c a (B *ᵥ g) := by
        intro g
        rw [hexp]
        simp only [hFH]
        rfl
      simp only [this]
      rw [integral_finsetSum]
      · exact sum_congr rfl fun c _ => by
          rw [integral_const_mul, integral_gaussianLinearLaw B (hHc c a)]
      · intro c _
        exact ((integrable_map_measure (hHc c a).aestronglyMeasurable
          (measurable_mulVec_const B).aemeasurable).1 (hHint c a)).const_mul _
    rw [integral_gaussianLinearLaw B]
    swap
    · exact (hf'.continuous).clm_apply (continuous_const.matrix_mulVec continuous_id)
    have h1 : ∀ g, fderiv ℝ f (B *ᵥ g) (A *ᵥ (B *ᵥ g))
        = ∑ a, ∑ k, (A * B) a k * (g k * F a (B *ᵥ g)) := by
      intro g
      rw [hexp]
      refine sum_congr rfl fun a _ => ?_
      rw [mulVec_mulVec]
      simp only [mulVec, dotProduct, sum_mul, mul_assoc, hF]
    simp only [h1]
    rw [integral_finsetSum]
    swap
    · exact fun a _ => integrable_finsetSum _ fun k _ => (hint a k).const_mul _
    have h2 : ∀ a, ∫ g, ∑ k, (A * B) a k * (g k * F a (B *ᵥ g)) ∂stdGaussianPi ι
        = ∑ c, (A * (B * Bᵀ)) a c * ∫ x, H c a x ∂gaussianLinearLaw B := by
      intro a
      rw [integral_finsetSum _ fun k _ => (hint a k).const_mul _]
      simp only [integral_const_mul, hibp, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      rw [← Matrix.mul_assoc, Matrix.mul_apply, sum_mul]
      exact sum_congr rfl fun k _ => by rw [transpose_apply, mul_assoc]
    simp only [h2]
    exact sum_comm
  -- the diffusion term
  have hint1 : Integrable (fun x => fderiv ℝ f x (A *ᵥ x)) (gaussianLinearLaw B) := by
    refine ((hf'.continuous).clm_apply
      (continuous_const.matrix_mulVec continuous_id)).integrable_of_hasCompactSupport ?_
    refine (hfc.fderiv ℝ).mono fun x hx h0 => hx ?_
    simp [h0]
  rw [integral_add hint1 (integrable_finsetSum _ fun a _ => (hHint a a).const_mul _), hdrift,
    integral_finsetSum _ fun a _ => (hHint a a).const_mul _]
  simp only [integral_const_mul]
  set m : ι → ι → ℝ := fun c a => ∫ x, H c a x ∂gaussianLinearLaw B with hm
  have hms : ∀ c a, m c a = m a c := fun c a =>
    integral_congr_ae (.of_forall fun x => hHs c a x)
  set M := A * (B * Bᵀ) with hM
  have hMT : B * Bᵀ * Aᵀ = Mᵀ := by
    rw [hM, transpose_mul, transpose_mul, transpose_transpose]
  have hentry : ∀ a c, M a c + M c a = -(diagonal (fun a => 2 * d a) a c) := by
    intro a c
    have := congrFun (congrFun h a) c
    rw [hMT, Matrix.add_apply, Matrix.add_apply, transpose_apply, Matrix.zero_apply] at this
    linarith
  have hsym : ∑ c, ∑ a, M a c * m c a = ∑ c, ∑ a, M c a * m c a := by
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by rw [hms]
  have htwo : ∑ c, ∑ a, M a c * m c a + ∑ c, ∑ a, M c a * m c a = -(2 * ∑ a, d a * m a a) := by
    rw [← sum_add_distrib, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← sum_add_distrib]
    simp only [← add_mul, hentry, diagonal_apply, neg_mul, ite_mul, zero_mul, sum_neg_distrib,
      sum_ite_eq', mem_univ, ite_true, mul_assoc]
  linarith

end PhysicsMath.Mathematics
