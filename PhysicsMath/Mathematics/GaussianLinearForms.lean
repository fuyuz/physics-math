module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Independence.CharacteristicFunction
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Linear forms of independent Gaussian variables

For independent centred Gaussian variables `Z k` with the variances `v k`, the linear form
`∑ a k Z k` is Gaussian, two linear forms have the covariance `∑ a k b k v k`, and a family of
linear forms is a Gaussian process. If all variances are equal, the law of `Z` does not change
under rotations. Also: the density of a product of Gaussian measures with arbitrary means and
variances. Pure probability theory; no physical assumption is used.

## Main results
- `hasLaw_sum_mul_of_pi_gaussian`, `integral_sum_mul_mul_sum_mul`: law and covariance
- `isGaussianProcess_sum_mul`
- `hasLaw_linearIsometry_pi_gaussian`: rotation invariance
- `pi_gaussianReal_eq_withDensity_prod`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysicsMath.Mathematics

variable {κ Ω : Type*} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {Z : Ω → κ → ℝ} {v : κ → ℝ≥0}

/-- The components of a vector with the product law are independent Gaussian variables. -/
private theorem hasLaw_eval_and_iIndepFun
    (h : HasLaw Z (Measure.pi fun k => gaussianReal 0 (v k)) P) :
    (∀ k, HasLaw (fun ω => Z ω k) (gaussianReal 0 (v k)) P)
      ∧ iIndepFun (fun k ω => Z ω k) P := by
  have hk : ∀ k, HasLaw (fun ω => Z ω k) (gaussianReal 0 (v k)) P := fun k =>
    (measurePreserving_eval (fun k => gaussianReal 0 (v k)) k).hasLaw.comp h
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_iff.2 inferInstance
  refine ⟨hk, (iIndepFun_iff_map_fun_eq_pi_map fun k => (hk k).aemeasurable).2 ?_⟩
  simp only [(hk _).map_eq]
  exact h.map_eq

/-- **A linear form of independent centred Gaussian variables is Gaussian**, with the variance
`∑ a k² v k`. -/
theorem hasLaw_sum_mul_of_pi_gaussian
    (h : HasLaw Z (Measure.pi fun k => gaussianReal 0 (v k)) P) (a : κ → ℝ) :
    HasLaw (fun ω => ∑ k, a k * Z ω k) (gaussianReal 0 (∑ k, a k ^ 2 * v k).toNNReal) P := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_iff.2 inferInstance
  obtain ⟨hk, hi⟩ := hasLaw_eval_and_iIndepFun h
  have hX : ∀ k, HasLaw (fun ω => a k * Z ω k)
      (gaussianReal 0 (a k ^ 2 * v k).toNNReal) P := by
    intro k
    have h' := gaussianReal_const_mul (hk k) (a k)
    rw [mul_zero] at h'
    convert h' using 2
    rw [Real.toNNReal_mul (sq_nonneg _), Real.toNNReal_coe,
      Real.toNNReal_of_nonneg (sq_nonneg _)]
  have hXm : ∀ k, AEMeasurable (fun ω => a k * Z ω k) P := fun k => (hX k).aemeasurable
  refine ⟨Finset.aemeasurable_fun_sum _ fun k _ => hXm k,
    Measure.ext_of_charFun (funext fun ξ => ?_)⟩
  have hind : iIndepFun (fun k ω => a k * Z ω k) P :=
    hi.comp (fun k x => a k * x) fun _ => by fun_prop
  have hnn : ∀ k, 0 ≤ a k ^ 2 * (v k : ℝ) := fun k => mul_nonneg (sq_nonneg _) (v k).2
  rw [hind.charFun_map_fun_sum_eq_prod hXm, Finset.prod_apply]
  simp only [(hX _).map_eq, charFun_gaussianReal]
  rw [← Complex.exp_sum]
  congr 1
  simp only [Real.coe_toNNReal _ (hnn _), Real.coe_toNNReal _ (Finset.sum_nonneg fun k _ => hnn k),
    Complex.ofReal_zero, mul_zero, zero_mul, zero_sub]
  rw [Finset.sum_neg_distrib, Complex.ofReal_sum, Finset.sum_mul, Finset.sum_div]

/-- A linear form of independent centred Gaussian variables is square integrable, its mean is `0`
and the mean of its square is `∑ a k² v k`. -/
theorem memLp_and_integral_sum_mul
    (h : HasLaw Z (Measure.pi fun k => gaussianReal 0 (v k)) P) (a : κ → ℝ) :
    MemLp (fun ω => ∑ k, a k * Z ω k) 2 P ∧ ∫ ω, ∑ k, a k * Z ω k ∂P = 0
      ∧ ∫ ω, (∑ k, a k * Z ω k) ^ 2 ∂P = ∑ k, a k ^ 2 * v k := by
  have hL := hasLaw_sum_mul_of_pi_gaussian h a
  have hV : 0 ≤ ∑ k, a k ^ 2 * (v k : ℝ) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (v k).2
  have h2 : MemLp (fun ω => ∑ k, a k * Z ω k) 2 P := by
    have := memLp_id_gaussianReal (μ := 0) (v := (∑ k, a k ^ 2 * (v k : ℝ)).toNNReal) 2
    rw [← hL.map_eq] at this
    exact (memLp_map_measure_iff aestronglyMeasurable_id hL.aemeasurable).1 this
  have h1 : ∫ ω, ∑ k, a k * Z ω k ∂P = 0 := by rw [hL.integral_eq, integral_id_gaussianReal]
  refine ⟨h2, h1, ?_⟩
  rw [← variance_of_integral_eq_zero hL.aemeasurable h1, hL.variance_eq, variance_id_gaussianReal,
    Real.coe_toNNReal _ hV]

/-- **The covariance of two linear forms** is `∑ a k b k v k`. -/
theorem integral_sum_mul_mul_sum_mul
    (h : HasLaw Z (Measure.pi fun k => gaussianReal 0 (v k)) P) (a b : κ → ℝ) :
    ∫ ω, (∑ k, a k * Z ω k) * (∑ k, b k * Z ω k) ∂P = ∑ k, a k * b k * v k := by
  obtain ⟨ha2, -, ha⟩ := memLp_and_integral_sum_mul h a
  obtain ⟨hb2, -, hb⟩ := memLp_and_integral_sum_mul h b
  obtain ⟨-, -, hab⟩ := memLp_and_integral_sum_mul h (a + b)
  have hadd : ∀ ω, ∑ k, (a + b) k * Z ω k = ∑ k, a k * Z ω k + ∑ k, b k * Z ω k := fun ω => by
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  have hrhs : ∑ k, (a + b) k ^ 2 * (v k : ℝ)
      = ∑ k, a k ^ 2 * v k + ∑ k, b k ^ 2 * v k + 2 * ∑ k, a k * b k * v k := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Pi.add_apply]; ring
  have hc : Integrable (fun ω => 2 * ((∑ k, a k * Z ω k) * (∑ k, b k * Z ω k))) P :=
    (ha2.integrable_mul hb2).const_mul 2
  have hsq : ∀ ω, (∑ k, (a + b) k * Z ω k) ^ 2
      = (∑ k, a k * Z ω k) ^ 2 + (∑ k, b k * Z ω k) ^ 2
        + 2 * ((∑ k, a k * Z ω k) * (∑ k, b k * Z ω k)) := fun ω => by
    rw [hadd]
    ring
  have i1 : Integrable (fun ω => (∑ k, a k * Z ω k) ^ 2 + (∑ k, b k * Z ω k) ^ 2) P :=
    ha2.integrable_sq.add hb2.integrable_sq
  simp only [hsq] at hab
  rw [integral_add i1 hc, integral_add ha2.integrable_sq hb2.integrable_sq, integral_const_mul,
    ha, hb, hrhs] at hab
  linarith

/-- **Linear forms of independent Gaussian variables form a Gaussian process.** -/
theorem isGaussianProcess_sum_mul {T : Type*}
    (h : HasLaw Z (Measure.pi fun k => gaussianReal 0 (v k)) P) (a : T → κ → ℝ) :
    IsGaussianProcess (fun t ω => ∑ k, a t k * Z ω k) P := by
  obtain ⟨hk, hi⟩ := hasLaw_eval_and_iIndepFun h
  have hZ : HasGaussianLaw (fun ω k => Z ω k) P :=
    hi.hasGaussianLaw fun k => (hk k).hasGaussianLaw
  have hX : IsGaussianProcess (fun k ω => Z ω k) P := by
    refine ⟨fun I => ?_⟩
    exact hZ.map (ContinuousLinearMap.pi fun i : I => ContinuousLinearMap.proj (R := ℝ) i.1)
  refine hX.of_isGaussianProcess fun t => ⟨Finset.univ,
    ∑ k, a t k • ContinuousLinearMap.proj (R := ℝ) ⟨k, Finset.mem_univ k⟩, fun ω => ?_⟩
  simp [_root_.sum_apply]

/-- **Rotation invariance**: independent centred Gaussian variables with a common variance stay so
after a linear isometry. -/
theorem hasLaw_linearIsometry_pi_gaussian {w : ℝ≥0}
    (h : HasLaw Z (Measure.pi fun _ : κ => gaussianReal 0 w) P)
    (U : EuclideanSpace ℝ κ ≃ₗᵢ[ℝ] EuclideanSpace ℝ κ) :
    HasLaw (fun ω => (U (WithLp.toLp 2 (Z ω))).ofLp)
      (Measure.pi fun _ : κ => gaussianReal 0 w) P := by
  set μ := Measure.pi fun _ : κ => gaussianReal 0 w with hμ
  have hcf : ∀ ξ : EuclideanSpace ℝ κ, charFun (μ.map (WithLp.toLp 2)) ξ
      = Complex.exp (-(w * ‖ξ‖ ^ 2 / 2 : ℝ)) := by
    intro ξ
    rw [hμ, charFun_pi]
    simp only [charFun_gaussianReal]
    rw [← Complex.exp_sum]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq]
    push_cast
    simp only [mul_zero, zero_mul, zero_sub, Finset.sum_neg_distrib, ← Finset.sum_div,
      Finset.mul_sum]
  have hmp : MeasurePreserving (fun x : κ → ℝ => (U (WithLp.toLp 2 x)).ofLp) μ μ := by
    refine ⟨by fun_prop, ?_⟩
    have hU : (μ.map (WithLp.toLp 2)).map U = μ.map (WithLp.toLp 2) := by
      refine Measure.ext_of_charFun (funext fun ξ => ?_)
      have : charFun ((μ.map (WithLp.toLp 2)).map U) ξ
          = charFun (μ.map (WithLp.toLp 2)) (U.symm ξ) := by
        rw [charFun_apply, charFun_apply, integral_map (by fun_prop)
          (Continuous.aestronglyMeasurable (by fun_prop))]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← U.inner_map_map x (U.symm ξ), U.apply_symm_apply]
      rw [this, hcf, hcf, U.symm.norm_map]
    have h2 := congrArg (Measure.map WithLp.ofLp) hU
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at h2
    have h3 : (WithLp.ofLp ∘ WithLp.toLp 2 : (κ → ℝ) → κ → ℝ) = id := funext fun _ => rfl
    rw [h3, Measure.map_id] at h2
    exact h2
  exact hmp.hasLaw.comp h

/-- The density of a product of Gaussian measures with the means `m k` and variances `v k`. -/
theorem pi_gaussianReal_eq_withDensity_prod (m : κ → ℝ) (hv : ∀ k, v k ≠ 0) :
    Measure.pi (fun k => gaussianReal (m k) (v k))
      = volume.withDensity fun x => ENNReal.ofReal (∏ k, gaussianPDFReal (m k) (v k) (x k)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : κ → ℝ => ∏ k, gaussianPDFReal (m k) (v k) (x k)) :=
    Integrable.fintype_prod fun k => integrable_gaussianPDFReal (m k) (v k)
  have h1 : ∫ x in Set.univ.pi s, ∏ k, gaussianPDFReal (m k) (v k) (x k)
      = ∏ k, ∫ y in s k, gaussianPDFReal (m k) (v k) y := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun k => volume.restrict (s k))
      (fun k => gaussianPDFReal (m k) (v k))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun x => Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _), h1,
    ENNReal.ofReal_prod_of_nonneg fun k _ =>
      integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun k _ => (gaussianReal_apply_eq_integral (m k) (hv k) (s k)).symm

end PhysicsMath.Mathematics
