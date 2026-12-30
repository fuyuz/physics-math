module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import PhysicsMath.Mathematics.SphereZonal

/-!
# The Fourier transform of `e^{-μr}/r` and the moments of `e^{-μr}` on `ℝ³`

`∫ e^{-i k·x} e^{-μ|x|}/|x| d³x = 4π/(|k|² + μ²)` and `∫ |x|^n e^{-μ|x|} d³x = 4π (n+2)!/μ^{n+3}`,
for `μ > 0`. The first follows from polar coordinates, the integral of a plane wave over the
sphere and a Laplace integral. Pure mathematics; no physical assumption is used.

## Main results
- `integral_eq_integral_Ioi_sphereMeasure`: polar coordinates
- `integral_sphere_cexp`: `∫ e^{-it n·a} dn = 4π sin t/t` for a unit vector `a`
- `integral_norm_pow_mul_exp_neg_norm`
- `integrable_exp_neg_div_norm`, `integral_cexp_inner_mul_exp_neg_div_norm`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Complex MeasureTheory Set Filter Metric
open scoped Real Topology

local notation "E₃" => EuclideanSpace ℝ (Fin 3)

/-- **Polar coordinates** in `ℝ³`: `d³x = r² dr dn`. -/
theorem integral_eq_integral_Ioi_sphereMeasure {F : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hF : Integrable F) :
    ∫ x, F x = ∫ r in Ioi (0 : ℝ), (r : ℂ) ^ 2
      * ∫ n, F (r • WithLp.toLp 2 n) ∂sphereMeasure 3 := by
  have hdim : Module.finrank ℝ E₃ - 1 = 2 := by simp
  have h0 : ∫ x, F x = ∫ x : ({0}ᶜ : Set E₃), F x ∂(volume.comap Subtype.val) := by
    rw [integral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hmp := (volume : Measure E₃).measurePreserving_homeomorphUnitSphereProd
  rw [hdim] at hmp
  set G : sphere (0 : E₃) 1 × Ioi (0 : ℝ) → ℂ := fun p => F ((p.2 : ℝ) • (p.1 : E₃)) with hG
  have hGh : ∀ x : ({0}ᶜ : Set E₃), G (homeomorphUnitSphereProd E₃ x) = F x := fun x => by
    have hx : ‖(x : E₃)‖ ≠ 0 := norm_ne_zero_iff.2 x.2
    simp [hG, smul_smul, hx]
  have hemb := (homeomorphUnitSphereProd E₃).measurableEmbedding
  have h1 : ∫ x, F x = ∫ p, G p
      ∂((volume : Measure E₃).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [h0, ← hmp.integral_comp hemb]
    exact integral_congr_ae (Eventually.of_forall fun x => (hGh x).symm)
  have hGi : Integrable G ((volume : Measure E₃).toSphere.prod (Measure.volumeIoiPow 2)) := by
    rw [← hmp.integrable_comp_emb hemb]
    have : Integrable (fun x : ({0}ᶜ : Set E₃) => F x) (volume.comap Subtype.val) := by
      have h := hF.integrableOn (s := ({0}ᶜ : Set E₃))
      rw [integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl] at h
      exact h
    exact this.congr (Eventually.of_forall fun x => (hGh x).symm)
  rw [h1, integral_prod_symm _ hGi, Measure.volumeIoiPow,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_subtype_comap measurableSet_Ioi]
  refine integral_congr_ae (Eventually.of_forall fun r => ?_)
  have hr : (0 : ℝ) ≤ r.1 := le_of_lt r.2
  have hs : ∫ n, F (r.1 • WithLp.toLp 2 n) ∂sphereMeasure 3
      = ∫ n : sphere (0 : E₃) 1, G (n, r) ∂(volume : Measure E₃).toSphere := by
    have hm : MeasurableEmbedding fun n : sphere (0 : E₃) 1 => WithLp.ofLp (n : E₃) := by
      refine Measurable.measurableEmbedding measurable_ofLp_sphere fun a b h => ?_
      exact Subtype.ext (WithLp.ofLp_injective 2 h)
    rw [sphereMeasure, hm.integral_map]
  simp only [ENNReal.toReal_ofReal (pow_nonneg hr 2), real_smul, hs, ofReal_pow]

/-- The integral of a plane wave over the unit sphere,
`∫ e^{-it n·a} dn = 4π sin t/t`. -/
theorem integral_sphere_cexp {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a = 1) {t : ℝ} (ht : t ≠ 0) :
    ∫ n, cexp (-(I * (t * (n ⬝ᵥ a) : ℝ))) ∂sphereMeasure 3 = (4 * π * (Real.sin t / t) : ℝ) := by
  have e : ∀ s : ℝ, cexp (-(I * (s : ℂ))) = (Real.cos s : ℂ) - (Real.sin s : ℂ) * I := by
    intro s
    rw [show -(I * (s : ℂ)) = ((-s : ℝ) : ℂ) * I by push_cast; ring, exp_mul_I,
      ← ofReal_cos, ← ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hc : Continuous fun n : Fin 3 → ℝ => ((Real.cos (t * (n ⬝ᵥ a)) : ℝ) : ℂ) := by
    unfold dotProduct
    fun_prop
  have hs : Continuous fun n : Fin 3 → ℝ => ((Real.sin (t * (n ⬝ᵥ a)) : ℝ) : ℂ) * I := by
    unfold dotProduct
    fun_prop
  have hcos : ∫ z in (-1 : ℝ)..1, Real.cos (t * z) = 2 * (Real.sin t / t) := by
    rw [intervalIntegral.integral_comp_mul_left _ ht, integral_cos, mul_neg, mul_one, Real.sin_neg,
      smul_eq_mul]
    ring
  have hsin : ∫ z in (-1 : ℝ)..1, Real.sin (t * z) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left _ ht, integral_sin, mul_neg, mul_one, Real.cos_neg,
      sub_self, smul_zero]
  simp only [e]
  rw [integral_sub (integrable_sphereMeasure_of_continuous hc)
      (integrable_sphereMeasure_of_continuous hs), integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal,
    integral_sphere_zonal ha (f := fun z => Real.cos (t * z)) (by fun_prop),
    integral_sphere_zonal ha (f := fun z => Real.sin (t * z)) (by fun_prop), hcos, hsin]
  push_cast
  ring

private theorem integral_Ioi_pow_mul_exp_neg {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-(μ * r)) = n.factorial / μ ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (by positivity) hμ
  rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial] at h
  simp only [Real.rpow_natCast] at h
  rw [h, ← Nat.cast_add_one, Real.rpow_natCast, one_div, inv_pow, inv_mul_eq_div]

private theorem integrableOn_pow_mul_exp_neg {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    IntegrableOn (fun r : ℝ => r ^ n * Real.exp (-(μ * r))) (Ioi 0) := by
  by_contra h
  have h0 := integral_undef h
  rw [integral_Ioi_pow_mul_exp_neg hμ] at h0
  have : (0 : ℝ) < n.factorial / μ ^ (n + 1) :=
    div_pos (Nat.cast_pos.2 n.factorial_pos) (pow_pos hμ _)
  exact this.ne' h0

theorem integrable_norm_pow_mul_exp_neg_norm {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖ ^ n * Real.exp (-(μ * ‖x‖)) := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => r ^ n * Real.exp (-(μ * r)))]
  refine (integrableOn_pow_mul_exp_neg hμ (n + 2)).congr_fun (fun r _ => ?_) measurableSet_Ioi
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  ring

private theorem integral_norm_eq (f : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ = 4 * π * ∫ r in Ioi (0 : ℝ), r ^ 2 * f r := by
  have hvol : volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) = π * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow,
      one_mul, ENNReal.toReal_ofReal (by positivity)]
  rw [integral_fun_norm_addHaar volume f, hvol, finrank_euclideanSpace, Fintype.card_fin]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

/-- `∫ |x|^n e^{-μ|x|} d³x = 4π (n+2)!/μ^{n+3}`. -/
theorem integral_norm_pow_mul_exp_neg_norm {μ : ℝ} (hμ : 0 < μ) (n : ℕ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ^ n * Real.exp (-(μ * ‖x‖))
      = 4 * π * ((n + 2).factorial / μ ^ (n + 3)) := by
  rw [integral_norm_eq fun r => r ^ n * Real.exp (-(μ * r)), ← integral_Ioi_pow_mul_exp_neg hμ]
  congr 2
  funext r
  ring

theorem integrable_exp_neg_div_norm {μ : ℝ} (hμ : 0 < μ) :
    Integrable fun x : EuclideanSpace ℝ (Fin 3) => Real.exp (-(μ * ‖x‖)) / ‖x‖ := by
  rw [integrable_fun_norm_addHaar volume (f := fun r => Real.exp (-(μ * r)) / r)]
  refine (integrableOn_pow_mul_exp_neg hμ 1).congr_fun (fun r (hr : 0 < r) => ?_)
    measurableSet_Ioi
  simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
  field_simp

/-- **The Fourier transform of `e^{-μr}/r`**:
`∫ e^{-i k·x} e^{-μ|x|}/|x| d³x = 4π/(|k|² + μ²)`. -/
theorem integral_cexp_inner_mul_exp_neg_div_norm {μ : ℝ} (hμ : 0 < μ)
    (k : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        cexp (-(I * (inner ℝ k x : ℝ))) * (Real.exp (-(μ * ‖x‖)) / ‖x‖ : ℝ)
      = (4 * π / (‖k‖ ^ 2 + μ ^ 2) : ℝ) := by
  have hy := (integrable_exp_neg_div_norm hμ).ofReal (𝕜 := ℂ)
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [inner_zero_left, ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul,
      norm_zero]
    rw [integral_complex_ofReal, integral_norm_eq fun r => Real.exp (-(μ * r)) / r]
    have h : ∫ r in Ioi (0 : ℝ), r ^ 2 * (Real.exp (-(μ * r)) / r) = (μ ^ 2)⁻¹ := by
      have h1 := integral_Ioi_pow_mul_exp_neg hμ 1
      rw [Nat.factorial_one, Nat.cast_one, one_div] at h1
      rw [← h1]
      refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) => ?_
      field_simp
    rw [h, zero_pow two_ne_zero, zero_add, div_eq_mul_inv]
  have hκ : 0 < ‖k‖ := norm_pos_iff.2 hk
  set κ := ‖k‖ with hκdef
  set a : Fin 3 → ℝ := κ⁻¹ • WithLp.ofLp k with ha
  have haa : a ⬝ᵥ a = 1 := by
    have h : WithLp.ofLp k ⬝ᵥ WithLp.ofLp k = κ ^ 2 := by
      rw [hκdef, EuclideanSpace.real_norm_sq_eq]
      simp [dotProduct, sq]
    rw [ha, smul_dotProduct, dotProduct_smul, h, smul_eq_mul, smul_eq_mul]
    field_simp
  have hF : Integrable fun x : EuclideanSpace ℝ (Fin 3) =>
      cexp (-(I * (inner ℝ k x : ℝ))) * (Real.exp (-(μ * ‖x‖)) / ‖x‖ : ℝ) := by
    refine hy.bdd_mul (c := 1) (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun x => ?_)
    rw [norm_exp]
    simp
  rw [integral_eq_integral_Ioi_sphereMeasure hF]
  have hint : ∀ r ∈ Ioi (0 : ℝ),
      (r : ℂ) ^ 2 * ∫ n, cexp (-(I * (inner ℝ k (r • WithLp.toLp 2 n) : ℝ)))
          * (Real.exp (-(μ * ‖r • WithLp.toLp 2 n‖)) / ‖r • WithLp.toLp 2 n‖ : ℝ) ∂sphereMeasure 3
      = ((4 * π / κ * (Real.exp (-(μ * r)) * Real.sin (κ * r)) : ℝ) : ℂ) := by
    intro r (hr : 0 < r)
    have hae : ∀ᵐ n ∂sphereMeasure 3, ‖WithLp.toLp 2 n‖ = 1 := by
      rw [sphereMeasure, ae_map_iff measurable_ofLp_sphere.aemeasurable]
      · exact Eventually.of_forall fun n => by simp
      · exact measurableSet_eq_fun (by fun_prop) measurable_const
    have h1 : ∫ n, cexp (-(I * (inner ℝ k (r • WithLp.toLp 2 n) : ℝ)))
          * (Real.exp (-(μ * ‖r • WithLp.toLp 2 n‖)) / ‖r • WithLp.toLp 2 n‖ : ℝ) ∂sphereMeasure 3
        = ∫ n, cexp (-(I * ((κ * r) * (n ⬝ᵥ a) : ℝ))) * (Real.exp (-(μ * r)) / r : ℝ)
          ∂sphereMeasure 3 := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with n hn
      have h2 : inner ℝ k (r • WithLp.toLp 2 n) = (κ * r) * (n ⬝ᵥ a) := by
        have h3 : inner ℝ k (WithLp.toLp 2 n) = n ⬝ᵥ WithLp.ofLp k := by
          rw [dotProduct_eq_inner, real_inner_comm, WithLp.toLp_ofLp]
        rw [real_inner_smul_right, h3, ha, dotProduct_smul, smul_eq_mul]
        field_simp
      rw [h2, norm_smul, hn, mul_one, Real.norm_of_nonneg hr.le]
    rw [h1, integral_mul_const, integral_sphere_cexp haa (mul_pos hκ hr).ne']
    have : (r : ℂ) ≠ 0 := ofReal_ne_zero.2 hr.ne'
    have : (κ : ℂ) ≠ 0 := ofReal_ne_zero.2 hκ.ne'
    push_cast
    field_simp
  have hlap : ∫ r in Ioi (0 : ℝ), Real.exp (-(μ * r)) * Real.sin (κ * r)
      = κ / (κ ^ 2 + μ ^ 2) := by
    set z : ℂ := -μ + κ * I with hz
    have hzre : z.re < 0 := by simpa [hz] using hμ
    have h := integral_exp_mul_complex_Ioi hzre 0
    have hi := integrableOn_exp_mul_complex_Ioi hzre 0
    have him : ∀ r : ℝ, (cexp (z * r)).im = Real.exp (-(μ * r)) * Real.sin (κ * r) := by
      intro r
      simp [Complex.exp_im, hz]
    simp only [← him]
    rw [show (∫ r in Ioi (0 : ℝ), (cexp (z * r)).im) = (∫ r in Ioi (0 : ℝ), cexp (z * r)).im from
      integral_im hi, h, ofReal_zero, mul_zero, Complex.exp_zero, neg_div, neg_im, one_div,
      inv_im, neg_div, neg_neg]
    have e1 : z.im = κ := by simp [hz]
    have e2 : normSq z = κ ^ 2 + μ ^ 2 := by
      rw [normSq_apply]
      simp [hz]
      ring
    rw [e1, e2]
  rw [setIntegral_congr_fun measurableSet_Ioi hint, integral_complex_ofReal, integral_const_mul,
    hlap]
  congr 1
  field_simp

end PhysicsMath.Mathematics
