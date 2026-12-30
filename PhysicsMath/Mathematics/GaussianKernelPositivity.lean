module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-!
# The Gaussian is a positive kernel

The function `exp (-‖u - v‖² / 2)` is the value of the characteristic function of the standard
Gaussian measure `γ` at `u - v`, that is `∫ e^{i⟨s,u⟩} e^{-i⟨s,v⟩} dγ(s)`. The inequality of
Cauchy and Schwarz in `L²(γ)` then bounds an integral that couples two sets of variables by the
two integrals in which each set is coupled to a copy of itself. Pure mathematics; no physical
assumption is used.

## Main results
- `integral_gaussian_coupling_self_nonneg`: `0 ≤ ∬ F F k(a x - a x')`
- `sq_integral_gaussian_coupling_le`:
  `(∬ F(x) G(y) k(a x - b y))² ≤ ∬ F F k(a x - a x') ∬ G G k(b y - b y')`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {Ω Ω' V : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {μ : Measure Ω} {ν : Measure Ω'} [SFinite μ] [SFinite ν] {F : Ω → ℝ} {G : Ω' → ℝ}
  {a : Ω → V} {b : Ω' → V}

/-- The Fourier integral `∫ F(x) e^{i⟨a x, s⟩} dμ(x)`. -/
private noncomputable def wave (μ : Measure Ω) (F : Ω → ℝ) (a : Ω → V) (s : V) : ℂ :=
  ∫ x, (F x : ℂ) * cexp (⟪a x, s⟫_ℝ * I) ∂μ

private theorem stronglyMeasurable_wave (hF : Measurable F) (ha : Measurable a) :
    StronglyMeasurable (wave μ F a) := by
  refine StronglyMeasurable.integral_prod_right
    (f := fun s x => (F x : ℂ) * cexp (⟪a x, s⟫_ℝ * I)) ?_
  exact Measurable.stronglyMeasurable (by fun_prop)

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [SFinite μ] in
private theorem norm_wave_le (s : V) : ‖wave μ F a s‖ ≤ ∫ x, ‖F x‖ ∂μ := by
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae ?_)
  refine .of_forall fun x => ?_
  dsimp only
  rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]

private theorem memLp_norm_wave (hF : Measurable F) (ha : Measurable a) :
    MemLp (fun s => ‖wave μ F a s‖) 2 (stdGaussian V) :=
  .of_bound (stronglyMeasurable_wave hF ha).norm.aestronglyMeasurable (∫ x, ‖F x‖ ∂μ)
    (.of_forall fun s => by rw [norm_norm]; exact norm_wave_le s)

/-- The overlap of two Fourier integrals in `L²(γ)` is the Gaussian coupling. -/
private theorem integral_wave_mul_conj (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F μ) (hGi : Integrable G ν) (ha : Measurable a) (hb : Measurable b) :
    ∫ s, wave μ F a s * conj (wave ν G b s) ∂stdGaussian V
      = ((∫ x, ∫ y, F x * G y * Real.exp (-‖a x - b y‖ ^ 2 / 2) ∂ν ∂μ : ℝ) : ℂ) := by
  set f : V → Ω × Ω' → ℂ := fun s p =>
    ((F p.1 * G p.2 : ℝ) : ℂ) * cexp (⟪a p.1 - b p.2, s⟫_ℝ * I) with hf
  have hprod : ∀ s, wave μ F a s * conj (wave ν G b s) = ∫ p, f s p ∂μ.prod ν := by
    intro s
    rw [wave, wave, ← integral_conj, ← integral_prod_mul]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [hf, map_mul, conj_ofReal, ← exp_conj, conj_I, inner_sub_left, ofReal_sub,
      ofReal_mul, sub_mul]
    rw [sub_eq_add_neg, Complex.exp_add, mul_neg]
    ring
  have hint : Integrable (Function.uncurry f) ((stdGaussian V).prod (μ.prod ν)) := by
    refine ((hFi.mul_prod hGi).norm.comp_snd (stdGaussian V)).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) (.of_forall fun p => ?_)
    rw [Function.uncurry, hf]
    dsimp only
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real]
  have hchar : ∀ p : Ω × Ω', ∫ s, f s p ∂stdGaussian V
      = ((F p.1 * G p.2 * Real.exp (-‖a p.1 - b p.2‖ ^ 2 / 2) : ℝ) : ℂ) := by
    intro p
    have h := charFun_stdGaussian (a p.1 - b p.2)
    rw [charFun_apply] at h
    simp only [hf, real_inner_comm _ (a p.1 - b p.2)]
    rw [integral_const_mul, h]
    push_cast
    rfl
  have hreal : Integrable (fun p : Ω × Ω' =>
      F p.1 * G p.2 * Real.exp (-‖a p.1 - b p.2‖ ^ 2 / 2)) (μ.prod ν) := by
    refine (hFi.mul_prod hGi).norm.mono' (Measurable.aestronglyMeasurable (by fun_prop))
      (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.2 (by linarith [sq_nonneg ‖a p.1 - b p.2‖]))
  simp only [hprod]
  rw [integral_integral_swap hint]
  simp only [hchar]
  rw [integral_complex_ofReal, integral_prod _ hreal]

private theorem integral_norm_wave_sq (hF : Measurable F) (hFi : Integrable F μ)
    (ha : Measurable a) :
    ∫ s, ‖wave μ F a s‖ ^ 2 ∂stdGaussian V
      = ∫ x, ∫ x', F x * F x' * Real.exp (-‖a x - a x'‖ ^ 2 / 2) ∂μ ∂μ := by
  have h := integral_wave_mul_conj hF hF hFi hFi ha ha
  simp only [mul_conj'] at h
  exact_mod_cast h

/-- **The Gaussian is a positive kernel**: `0 ≤ ∬ F(x) F(x') e^{-‖a x - a x'‖²/2}`. -/
theorem integral_gaussian_coupling_self_nonneg (hF : Measurable F) (hFi : Integrable F μ)
    (ha : Measurable a) :
    0 ≤ ∫ x, ∫ x', F x * F x' * Real.exp (-‖a x - a x'‖ ^ 2 / 2) ∂μ ∂μ :=
  integral_norm_wave_sq hF hFi ha ▸ integral_nonneg fun _ => sq_nonneg _

/-- **The Gaussian coupling of two sets of variables** is bounded by the couplings of each set to
a copy of itself. -/
theorem sq_integral_gaussian_coupling_le (hF : Measurable F) (hG : Measurable G)
    (hFi : Integrable F μ) (hGi : Integrable G ν) (ha : Measurable a) (hb : Measurable b) :
    (∫ x, ∫ y, F x * G y * Real.exp (-‖a x - b y‖ ^ 2 / 2) ∂ν ∂μ) ^ 2
      ≤ (∫ x, ∫ x', F x * F x' * Real.exp (-‖a x - a x'‖ ^ 2 / 2) ∂μ ∂μ)
        * ∫ y, ∫ y', G y * G y' * Real.exp (-‖b y - b y'‖ ^ 2 / 2) ∂ν ∂ν := by
  have h1 : |∫ x, ∫ y, F x * G y * Real.exp (-‖a x - b y‖ ^ 2 / 2) ∂ν ∂μ|
      ≤ ∫ s, ‖wave μ F a s‖ * ‖wave ν G b s‖ ∂stdGaussian V := by
    rw [← Real.norm_eq_abs, ← norm_real, ← integral_wave_mul_conj hF hG hFi hGi ha hb]
    refine (norm_integral_le_integral_norm _).trans_eq
      (integral_congr_ae (.of_forall fun s => ?_))
    simp only [norm_mul, RCLike.norm_conj]
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := stdGaussian V) Real.HolderConjugate.two_two
    (.of_forall fun s => norm_nonneg (wave μ F a s))
    (.of_forall fun s => norm_nonneg (wave ν G b s))
    (by simpa using memLp_norm_wave (μ := μ) hF ha)
    (by simpa using memLp_norm_wave (μ := ν) hG hb)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow] at h2
  have h0 : 0 ≤ ∫ s, ‖wave μ F a s‖ ^ 2 ∂stdGaussian V :=
    integral_nonneg fun s => sq_nonneg _
  have h0' : 0 ≤ ∫ s, ‖wave ν G b s‖ ^ 2 ∂stdGaussian V :=
    integral_nonneg fun s => sq_nonneg _
  rw [← integral_norm_wave_sq hF hFi ha, ← integral_norm_wave_sq hG hGi hb, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (h1.trans h2) 2).trans_eq ?_
  rw [mul_pow, Real.sq_sqrt h0, Real.sq_sqrt h0']

end PhysicsMath.Mathematics
