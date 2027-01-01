module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import PhysicsMath.Mathematics.AlgebraicCosineTransform
public import PhysicsMath.Mathematics.ModifiedBesselZero

/-!
# Basset's integrals

`∫₀^∞ cos(ξu) (1 + u²)^(-3/2) du = ξ K₁(ξ)` and `∫₀^∞ u sin(ξu) (1 + u²)^(-3/2) du = ξ K₀(ξ)`
for `ξ > 0`. Here `K₀ = macdonaldIm 0` and `K₁ = macdonaldMoment 0 1`. The weight
`(1 + u²)^(-3/2)` is an integral over Gaussians, `(2/√π) ∫₀^∞ √s e^{-s(1+u²)} ds`, which gives
`∫₀^∞ e^{-s - ξ²/(4s)} ds` for the cosine transform; the substitution `s = (ξ/2) eᵗ` turns this
into Macdonald's integral. The sine transform is the derivative.

## Main results
- `algebraicCosine_eq_integral_exp`: `g(ξ) = ∫₀^∞ e^{-s - ξ²/(4s)} ds`
- `algebraicCosine_eq_mul_macdonald`
- `integral_mul_sin_mul_algebraicWeight`
- `integral_cexp_mul_mul_algebraicWeight`: the Fourier transform of `u (1 + u²)^(-3/2)`

## References
- A. B. Basset, *A Treatise on Hydrodynamics*, vol. 2 (1888)
- NIST Digital Library of Mathematical Functions, §10.32
-/

@[expose] public section

open Real MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

private theorem integral_sqrt_mul_exp (u : ℝ) :
    ∫ s in Ioi (0 : ℝ), √s * exp (-((1 + u ^ 2) * s)) = √π / 2 * algebraicWeight u := by
  have hr : 0 < 1 + u ^ 2 := by positivity
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := 3 / 2) (by norm_num) hr
  have e1 : ∀ s : ℝ, √s = s ^ ((3 : ℝ) / 2 - 1) := fun s => by
    rw [sqrt_eq_rpow]
    norm_num
  have e2 : Gamma (3 / 2) = √π / 2 := by
    rw [show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have e3 : (1 / (1 + u ^ 2)) ^ ((3 : ℝ) / 2) = algebraicWeight u := by
    rw [algebraicWeight, one_div, inv_rpow hr.le, sqrt_eq_rpow,
      ← rpow_mul_natCast hr.le]
    norm_num
  have e4 : ∫ s in Ioi (0 : ℝ), √s * exp (-((1 + u ^ 2) * s))
      = ∫ s in Ioi (0 : ℝ), s ^ ((3 : ℝ) / 2 - 1) * exp (-((1 + u ^ 2) * s)) :=
    setIntegral_congr_fun measurableSet_Ioi fun s _ => by simp only [e1 s]
  rw [e4, h, e2, e3, mul_comm]

/-- **The cosine transform as an integral over Gaussians**:
`g(ξ) = ∫₀^∞ e^{-s - ξ²/(4s)} ds`. -/
theorem algebraicCosine_eq_integral_exp (ξ : ℝ) :
    algebraicCosine ξ = ∫ s in Ioi (0 : ℝ), exp (-s - ξ ^ 2 / (4 * s)) := by
  set F : ℝ → ℝ → ℂ := fun u s => Complex.exp (Complex.I * (ξ * u : ℝ))
    * ((√s * exp (-((1 + u ^ 2) * s)) : ℝ) : ℂ) with hF
  have hnorm : ∀ u s, ‖F u s‖ = √s * exp (-s) * exp (-s * u ^ 2) := by
    intro u s
    simp only [hF]
    rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real, norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le), mul_assoc,
      ← exp_add]
    congr 2
    ring
  have hFm : AEStronglyMeasurable (Function.uncurry F)
      (volume.prod (volume.restrict (Ioi 0))) :=
    Continuous.aestronglyMeasurable (by simp only [hF, Function.uncurry_def]; fun_prop)
  have hgauss : ∀ s : ℝ, 0 < s → √s * √(π / s) = √π := by
    intro s hs
    rw [← sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne']
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    refine (integrable_prod_iff' hFm).2 ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      refine ((integrable_exp_neg_mul_sq hs).const_mul (√s * exp (-s))).mono'
        (Continuous.aestronglyMeasurable (by simp only [hF, Function.uncurry_def]; fun_prop))
        (Eventually.of_forall fun u => (hnorm u s).le)
    · refine ((integrableOn_exp_neg_Ioi 0).const_mul √π).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      simp only [Function.uncurry_apply_pair, hnorm]
      rw [integral_const_mul, integral_gaussian, ← hgauss s hs]
      ring
  have hswap := integral_integral_swap hint
  have hu : ∀ u, ∫ s in Ioi (0 : ℝ), F u s
      = ((√π / 2 : ℝ) : ℂ)
        * (Complex.exp (Complex.I * (ξ * u : ℝ)) * (algebraicWeight u : ℂ)) := by
    intro u
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, integral_sqrt_mul_exp]
    push_cast
    ring
  have hs : ∀ s ∈ Ioi (0 : ℝ), ∫ u, F u s = ((√π * exp (-s - ξ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
    intro s (hs : 0 < s)
    have h1 : ∀ u, F u s = ((√s * exp (-s) : ℝ) : ℂ)
        * (Complex.exp (-(s : ℂ) * (u : ℂ) ^ 2) * Complex.exp (Complex.I * (ξ : ℂ) * u)) := by
      intro u
      simp only [hF]
      rw [show -((1 + u ^ 2) * s) = -s + -(s * u ^ 2) by ring, exp_add]
      push_cast
      ring_nf
    have h2 := fourierIntegral_gaussian (b := (s : ℂ)) (by simpa using hs) (ξ : ℂ)
    have h3 : ((π : ℂ) / s) ^ (1 / 2 : ℂ) = ((√(π / s) : ℝ) : ℂ) := by
      rw [sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg pi_pos.le hs.le)]
      norm_num
    have h4 : Complex.exp (-(ξ : ℂ) ^ 2 / (4 * s)) = ((exp (-ξ ^ 2 / (4 * s)) : ℝ) : ℂ) := by
      push_cast
      rfl
    have h5 : √s * exp (-s) * (√(π / s) * exp (-ξ ^ 2 / (4 * s)))
        = √π * exp (-s - ξ ^ 2 / (4 * s)) := by
      rw [sub_eq_add_neg, exp_add, ← neg_div, ← hgauss s hs]
      ring
    simp only [h1]
    rw [integral_const_mul]
    have h6 : (fun u : ℝ => Complex.exp (-(s : ℂ) * (u : ℂ) ^ 2)
        * Complex.exp (Complex.I * (ξ : ℂ) * u))
        = fun u : ℝ => Complex.exp (Complex.I * (ξ : ℂ) * u)
          * Complex.exp (-(s : ℂ) * (u : ℂ) ^ 2) := funext fun u => mul_comm _ _
    rw [h6, h2, h3, h4, ← h5]
    push_cast
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hs] at hswap
  simp only [hu] at hswap
  rw [integral_const_mul, integral_cexp_mul_algebraicWeight, integral_complex_ofReal,
    integral_const_mul] at hswap
  have h : √π / 2 * (2 * algebraicCosine ξ)
      = √π * ∫ s in Ioi (0 : ℝ), exp (-s - ξ ^ 2 / (4 * s)) := by exact_mod_cast hswap
  have hp : √π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
  exact mul_left_cancel₀ hp (by linear_combination h)

private theorem integral_exp_eq_mul_macdonald {x : ℝ} (hx : 0 < x) :
    ∫ s in Ioi (0 : ℝ), exp (-s - x ^ 2 / (4 * s)) = x * macdonaldMoment 0 1 x := by
  set f : ℝ → ℝ := fun t => x / 2 * exp t with hf
  have hd : ∀ t, HasDerivAt f (f t) t := fun t => (hasDerivAt_exp t).const_mul (x / 2)
  have hinj : InjOn f univ := fun a _ b _ h =>
    exp_injective (mul_left_cancel₀ (div_pos hx two_pos).ne' h)
  have himg : f '' univ = Ioi 0 := by
    rw [image_univ]
    refine Subset.antisymm (range_subset_iff.2 fun t => mul_pos (div_pos hx two_pos) (exp_pos t))
      fun s (hs : 0 < s) => ⟨log (2 * s / x), ?_⟩
    simp only [hf]
    rw [exp_log (div_pos (mul_pos two_pos hs) hx)]
    have := hx.ne'
    field_simp
  set G : ℝ → ℝ := fun t => x / 2 * exp t * exp (-(x * cosh t)) with hG
  have hval : ∀ t, |f t| • exp (-(f t) - x ^ 2 / (4 * f t)) = G t := by
    intro t
    have h0 : 0 < f t := mul_pos (div_pos hx two_pos) (exp_pos t)
    have e : -(f t) - x ^ 2 / (4 * f t) = -(x * cosh t) := by
      simp only [hf, cosh_eq, exp_neg]
      have := hx.ne'
      have := (exp_pos t).ne'
      field_simp
      ring
    rw [abs_of_pos h0, e, smul_eq_mul]
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun t _ => (hd t).hasDerivWithinAt) hinj (fun s => exp (-s - x ^ 2 / (4 * s)))
  rw [himg, setIntegral_univ] at h
  simp only [hval] at h
  -- the integral over the line, folded to the positive half
  have hc : IntegrableOn (fun t => cosh t * exp (-(x * cosh t))) (Ioi 0) := by
    refine (integrableOn_macdonald 0 1 hx).congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [zero_mul, cos_zero, mul_one, pow_one]
  have hbound : ∀ t ∈ Ioi (0 : ℝ), ∀ y : ℝ, |y| = t →
      ‖G y‖ ≤ x * (cosh t * exp (-(x * cosh t))) := by
    intro t _ y hy
    have e1 : cosh y = cosh t := by rw [← hy, cosh_abs]
    have e2 : exp y ≤ 2 * cosh t := by
      have := exp_pos (-y)
      rw [← e1, cosh_eq]
      linarith
    rw [norm_of_nonneg (by positivity), hG]
    simp only [e1]
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
    have := mul_le_mul_of_nonneg_left e2 (div_pos hx two_pos).le
    linarith
  have hG1 : IntegrableOn G (Ioi 0) := by
    refine (hc.const_mul x).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact hbound t ht t (abs_of_pos ht)
  have hG2 : IntegrableOn (fun t => G (-t)) (Ioi 0) := by
    refine (hc.const_mul x).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    exact hbound t ht (-t) (by rw [abs_neg, abs_of_pos ht])
  have hG3 : IntegrableOn G (Iic 0) := by
    have h3 := IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) (f := fun t => G (-t))
      (by
        rw [neg_zero]
        exact hG2.congr_set_ae Ioi_ae_eq_Ici.symm)
    simpa only [neg_neg] using h3
  have hsum : ∀ t, G t + G (-t) = x * (cosh t * exp (-(x * cosh t))) := by
    intro t
    simp only [hG, cosh_neg]
    rw [cosh_eq t]
    ring
  rw [h, ← intervalIntegral.integral_Iic_add_Ioi hG3 hG1, ← neg_zero, ← integral_comp_neg_Ioi,
    neg_zero, ← integral_add hG2 hG1]
  simp only [add_comm (G (-_)), hsum]
  rw [integral_const_mul]
  simp only [macdonaldMoment, zero_mul, cos_zero, mul_one, pow_one]

/-- **Basset's integral of order one**: `∫₀^∞ cos(ξu) (1 + u²)^(-3/2) du = ξ K₁(ξ)`. -/
theorem algebraicCosine_eq_mul_macdonald {ξ : ℝ} (hξ : 0 < ξ) :
    algebraicCosine ξ = ξ * macdonaldMoment 0 1 ξ := by
  rw [algebraicCosine_eq_integral_exp, integral_exp_eq_mul_macdonald hξ]

/-- `K₁' = -K₁/x - K₀`. -/
theorem hasDerivAt_macdonaldMoment_one {x : ℝ} (hx : 0 < x) :
    HasDerivAt (macdonaldMoment 0 1)
      (-(macdonaldMoment 0 1 x / x) - macdonaldIm 0 x) x := by
  refine (hasDerivAt_macdonaldMoment 0 1 hx).congr_deriv ?_
  have h := macdonaldIm_ode 0 hx
  rw [zero_pow two_ne_zero, zero_div, zero_sub, neg_one_mul, neg_div] at h
  linear_combination -h

private theorem integrableOn_mul_weight :
    IntegrableOn (fun u => u * algebraicWeight u) (Ioi 0) :=
  integrable_mul_algebraicWeight.integrableOn

private theorem integrableOn_mul_sin_mul_weight (ξ : ℝ) :
    IntegrableOn (fun u => u * sin (ξ * u) * algebraicWeight u) (Ioi 0) := by
  refine integrableOn_mul_weight.norm.mono' (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun u => ?_)
  rw [mul_right_comm, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

private theorem hasDerivAt_algebraicCosine (ξ : ℝ) :
    HasDerivAt algebraicCosine (-∫ u in Ioi (0 : ℝ), u * sin (ξ * u) * algebraicWeight u) ξ := by
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Ioi 0))
    (F := fun y u => cos (y * u) * algebraicWeight u)
    (F' := fun y u => -(u * sin (y * u) * algebraicWeight u))
    (bound := fun u => ‖u * algebraicWeight u‖) (x₀ := ξ) (s := univ) univ_mem
    (Eventually.of_forall fun y => Continuous.aestronglyMeasurable (by fun_prop))
    (integrableOn_algebraicWeight.mono' (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => by
        rw [norm_mul, norm_of_nonneg (algebraicWeight_nonneg u)]
        exact mul_le_of_le_one_left (algebraicWeight_nonneg u) (abs_cos_le_one _)))
    (Continuous.aestronglyMeasurable (by fun_prop))
    (Eventually.of_forall fun u y _ => by
      rw [norm_neg, mul_right_comm, norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _))
    integrableOn_mul_weight.norm
    (Eventually.of_forall fun u y _ => by
      refine (((hasDerivAt_id' y).mul_const u).cos.mul_const (algebraicWeight u)).congr_deriv ?_
      ring)
  refine h.2.congr_deriv ?_
  rw [integral_neg]

/-- **Basset's integral of order zero**: `∫₀^∞ u sin(ξu) (1 + u²)^(-3/2) du = ξ K₀(ξ)`. -/
theorem integral_mul_sin_mul_algebraicWeight {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ u in Ioi (0 : ℝ), u * sin (ξ * u) * algebraicWeight u = ξ * macdonaldIm 0 ξ := by
  have h1 : HasDerivAt algebraicCosine (-(ξ * macdonaldIm 0 ξ)) ξ := by
    have h := (hasDerivAt_id' ξ).mul (hasDerivAt_macdonaldMoment_one hξ)
    refine (h.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds hξ] with y hy
      exact algebraicCosine_eq_mul_macdonald hy
    · have := hξ.ne'
      field_simp
      ring
  exact neg_injective ((hasDerivAt_algebraicCosine ξ).unique h1)

/-- **The Fourier transform of `u (1 + u²)^(-3/2)` on the line** is `2iξ K₀(ξ)` for `ξ > 0`. -/
theorem integral_cexp_mul_mul_algebraicWeight {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ u : ℝ, Complex.exp (Complex.I * (ξ * u : ℝ)) * ((u * algebraicWeight u : ℝ) : ℂ)
      = 2 * Complex.I * ((ξ * macdonaldIm 0 ξ : ℝ) : ℂ) := by
  set F : ℝ → ℂ := fun u =>
    Complex.exp (Complex.I * (ξ * u : ℝ)) * ((u * algebraicWeight u : ℝ) : ℂ) with hF
  have hFi : Integrable F := by
    refine integrable_mul_algebraicWeight.norm.mono'
      (by rw [hF]; exact Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun u => ?_)
    rw [hF, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_real]
  have h2 : ∀ u, F (-u) + F u
      = 2 * Complex.I * ((u * sin (ξ * u) * algebraicWeight u : ℝ) : ℂ) := by
    intro u
    have e : ∀ z : ℂ, Complex.exp (Complex.I * z)
        = Complex.cos z + Complex.sin z * Complex.I := fun z => by
      rw [mul_comm, Complex.exp_mul_I]
    simp only [hF, algebraicWeight_neg, mul_neg, neg_mul, e]
    push_cast
    rw [Complex.cos_neg, Complex.sin_neg]
    ring
  rw [← intervalIntegral.integral_Iic_add_Ioi hFi.integrableOn hFi.integrableOn (b := 0),
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero,
    ← integral_add hFi.comp_neg.integrableOn hFi.integrableOn]
  simp only [h2]
  rw [integral_const_mul, integral_complex_ofReal, integral_mul_sin_mul_algebraicWeight hξ]

end PhysicsMath.Mathematics
