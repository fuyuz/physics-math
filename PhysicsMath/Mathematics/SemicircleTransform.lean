module

public import PhysicsMath.Mathematics.ResolventBounds
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# The semicircle distribution and its Stieltjes transform

The measure with density `√(4 - x²)/(2π)` on `[-2, 2]` is a probability measure, and its
Stieltjes transform `∫ (z - x)⁻¹ dμ` is the root `m` of `m² - z m + 1 = 0` with
`Im m · Im z < 0`. Pure mathematics; no physical assumption is used.

## Main definitions
- `semicircleDensity`, `semicircleMeasure`

## Main results
- `integral_semicircleMeasure_cos`: the substitution `x = 2 cos θ`
- `integral_inv_sub_semicircleMeasure`
- `exists_semicircle_root`
-/

@[expose] public section

open MeasureTheory Real Set intervalIntegral
open scoped ENNReal

namespace PhysicsMath.Mathematics

/-- The density `√(4 - x²)/(2π)` of the semicircle distribution; it vanishes outside
`[-2, 2]`. -/
noncomputable def semicircleDensity (x : ℝ) : ℝ := √(4 - x ^ 2) / (2 * π)

theorem semicircleDensity_nonneg (x : ℝ) : 0 ≤ semicircleDensity x :=
  div_nonneg (sqrt_nonneg _) two_pi_pos.le

theorem continuous_semicircleDensity : Continuous semicircleDensity := by
  unfold semicircleDensity
  fun_prop

/-- The **semicircle distribution**. -/
noncomputable def semicircleMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (semicircleDensity x)

theorem semicircleDensity_eq_zero {x : ℝ} (hx : x ∉ Ioc (-2 : ℝ) 2) :
    semicircleDensity x = 0 := by
  have h : 4 - x ^ 2 ≤ 0 := by
    rcases not_and_or.1 hx with h | h
    · nlinarith [not_lt.1 h]
    · nlinarith [not_le.1 h]
  rw [semicircleDensity, sqrt_eq_zero'.2 h, zero_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The substitution `x = 2 cos θ`. -/
theorem integral_semicircleMeasure_cos [CompleteSpace E] {f : ℝ → E} (hf : Continuous f) :
    ∫ x, f x ∂semicircleMeasure = (2 / π) • ∫ θ in (0 : ℝ)..π, sin θ ^ 2 • f (2 * cos θ) := by
  have h1 : ∫ x, f x ∂semicircleMeasure = ∫ x in (-2 : ℝ)..2, semicircleDensity x • f x := by
    rw [semicircleMeasure, integral_withDensity_eq_integral_toReal_smul
      continuous_semicircleDensity.measurable.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top),
      intervalIntegral.integral_of_le (by norm_num),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        rw [semicircleDensity_eq_zero hx, zero_smul]]
    simp only [ENNReal.toReal_ofReal (semicircleDensity_nonneg _)]
  have h2 := intervalIntegral.integral_deriv_smul_comp' (a := π) (b := 0)
    (f := fun θ => 2 * cos θ) (f' := fun θ => 2 * -sin θ)
    (g := fun x => semicircleDensity x • f x)
    (fun θ _ => (hasDerivAt_cos θ).const_mul 2) (by fun_prop)
    (continuous_semicircleDensity.smul hf).continuousOn
  simp only [Function.comp_def, cos_pi, cos_zero] at h2
  norm_num only at h2
  rw [h1, ← h2, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg,
    ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun θ hθ => ?_
  rw [uIcc_of_le pi_pos.le] at hθ
  have hs : √(4 - (2 * cos θ) ^ 2) = 2 * sin θ := by
    have e : 4 - (2 * cos θ) ^ 2 = (2 * sin θ) ^ 2 := by
      linear_combination -4 * sin_sq_add_cos_sq θ
    rw [e, sqrt_sq (mul_nonneg two_pos.le (sin_nonneg_of_mem_Icc hθ))]
  simp only [semicircleDensity, hs, smul_smul, ← neg_smul]
  congr 1
  field_simp

instance : IsProbabilityMeasure semicircleMeasure := by
  have h : semicircleMeasure.real univ = 1 := by
    have h := integral_semicircleMeasure_cos (f := fun _ => (1 : ℝ)) continuous_const
    simp only [MeasureTheory.integral_const, smul_eq_mul, mul_one, integral_sin_sq,
      sin_zero, sin_pi,
      zero_mul, sub_zero, zero_add] at h
    rw [h]
    field_simp
  refine ⟨?_⟩
  rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h
  exact h

private theorem integral_sin_mul_sin_succ (n : ℕ) :
    ∫ θ in (0 : ℝ)..π, sin θ * sin ((n + 1 : ℕ) * θ) = if n = 0 then π / 2 else 0 := by
  split_ifs with h
  · subst h
    simp only [zero_add, Nat.cast_one, one_mul, ← sq, integral_sin_sq, sin_zero, sin_pi,
      zero_mul, sub_zero, zero_add]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
    set F : ℝ → ℝ := fun θ => sin (n * θ) / (2 * n) - sin ((n + 2) * θ) / (2 * (n + 2)) with hF
    have hd : ∀ θ : ℝ, HasDerivAt F (sin θ * sin ((n + 1 : ℕ) * θ)) θ := fun θ => by
      have h1 := (((hasDerivAt_id θ).const_mul (n : ℝ)).sin).div_const (2 * n)
      have h2 := (((hasDerivAt_id θ).const_mul ((n : ℝ) + 2)).sin).div_const (2 * (n + 2))
      refine (h1.sub h2).congr_deriv ?_
      have e1 : (n : ℝ) * θ = (n + 1 : ℕ) * θ - θ := by
        push_cast
        ring
      have e2 : ((n : ℝ) + 2) * θ = (n + 1 : ℕ) * θ + θ := by
        push_cast
        ring
      simp only [id_eq]
      rw [e1, e2, cos_sub, cos_add]
      field_simp
      ring
    rw [integral_eq_sub_of_hasDerivAt (fun θ _ => hd θ)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    have h1 : sin ((n : ℝ) * π) = 0 := sin_nat_mul_pi n
    have h2 : sin (((n : ℝ) + 2) * π) = 0 := by
      exact_mod_cast sin_nat_mul_pi (n + 2)
    simp only [hF, h1, h2, mul_zero, sin_zero, zero_div, sub_self]

private theorem norm_lt_one_of_semicircle_root {z m : ℂ}
    (hm : m ^ 2 - z * m + 1 = 0) (him : m.im * z.im < 0) : ‖m‖ < 1 := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  have hz' : z = m + m⁻¹ := by
    field_simp
    linear_combination -hm
  have hpos : 0 < Complex.normSq m := Complex.normSq_pos.2 hm0
  have h : z.im = m.im * (1 - (Complex.normSq m)⁻¹) := by
    rw [hz', Complex.add_im, Complex.inv_im]
    ring
  have h1 : 1 - (Complex.normSq m)⁻¹ < 0 := by
    by_contra hc
    rw [h, ← mul_assoc] at him
    exact absurd him (not_lt.2 (mul_nonneg (mul_self_nonneg _) (not_lt.1 hc)))
  rw [sub_neg, one_lt_inv₀ hpos, Complex.normSq_eq_norm_sq] at h1
  exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h1

/-- The generating function of the Chebyshev polynomials of the second kind: the Fourier series
`∑ m^(n+1) sin ((n+1) θ) = sin θ/(z - 2 cos θ)` for `z = m + 1/m` and `|m| < 1`. -/
private theorem hasSum_pow_mul_sin {z m : ℂ} (hm : m ^ 2 - z * m + 1 = 0) (hn : ‖m‖ < 1)
    {θ : ℝ} (hd' : z - ((2 * cos θ : ℝ) : ℂ) ≠ 0) :
    HasSum (fun n : ℕ => m ^ (n + 1) * (sin ((n + 1 : ℕ) * θ) : ℂ))
      ((sin θ : ℂ) * (z - ((2 * cos θ : ℝ) : ℂ))⁻¹) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hm
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with he
  set e' : ℂ := Complex.exp (-(θ : ℂ) * Complex.I) with he'
  have hee : e * e' = 1 := by
    rw [he, he', ← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hne : ‖e‖ = 1 := by rw [he, Complex.norm_exp_ofReal_mul_I]
  have hne' : ‖e'‖ = 1 := by
    rw [he', ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]
  have hq : ‖m * e‖ < 1 := by rwa [norm_mul, hne, mul_one]
  have hp : ‖m * e'‖ < 1 := by rwa [norm_mul, hne', mul_one]
  have hsin : ∀ n : ℕ, (sin ((n + 1 : ℕ) * θ) : ℂ)
      = (e ^ (n + 1) - e' ^ (n + 1)) * (-Complex.I / 2) := fun n => by
    rw [Complex.ofReal_sin, Complex.sin, he, he', ← Complex.exp_natCast_mul,
      ← Complex.exp_natCast_mul]
    push_cast
    ring_nf
  have h1 := (hasSum_geometric_of_norm_lt_one hq).mul_left (m * e)
  have h2 := (hasSum_geometric_of_norm_lt_one hp).mul_left (m * e')
  have h := (h1.sub h2).mul_right (-Complex.I / 2)
  have hfun : (fun n : ℕ => m ^ (n + 1) * (sin ((n + 1 : ℕ) * θ) : ℂ))
      = fun n => (m * e * (m * e) ^ n - m * e' * (m * e') ^ n) * (-Complex.I / 2) := by
    funext n
    rw [hsin, ← pow_succ', ← pow_succ', mul_pow, mul_pow]
    ring
  have hq1 : 1 - m * e ≠ 0 := sub_ne_zero.2 fun h => by
    rw [← h, norm_one] at hq
    exact lt_irrefl _ hq
  have hp1 : 1 - m * e' ≠ 0 := sub_ne_zero.2 fun h => by
    rw [← h, norm_one] at hp
    exact lt_irrefl _ hp
  have hs : (sin θ : ℂ) = (e - e') * (-Complex.I / 2) := by
    have := hsin 0
    simpa only [zero_add, Nat.cast_one, one_mul, pow_one] using this
  have hc : ((2 * cos θ : ℝ) : ℂ) = e + e' := by
    rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, he, he']
    push_cast
    ring
  have hprod : (1 - m * e) * (1 - m * e') = m * (z - (e + e')) := by
    linear_combination hm + m ^ 2 * hee
  rw [hfun]
  convert h using 1
  have hd : z - (e + e') ≠ 0 := hc ▸ hd'
  have e1 : m * e * (1 - m * e)⁻¹ - m * e' * (1 - m * e')⁻¹
      = m * (e - e') / ((1 - m * e) * (1 - m * e')) := by
    field_simp
    ring
  rw [e1, hprod, mul_div_mul_left _ _ hm0, hs, hc]
  ring

/-- **The Stieltjes transform of the semicircle distribution.** -/
theorem integral_inv_sub_semicircleMeasure {z m : ℂ} (hz : z.im ≠ 0)
    (hm : m ^ 2 - z * m + 1 = 0) (him : m.im * z.im < 0) :
    ∫ x : ℝ, (z - x)⁻¹ ∂semicircleMeasure = m := by
  have hn := norm_lt_one_of_semicircle_root hm him
  have hden : ∀ x : ℝ, z - (x : ℂ) ≠ 0 := sub_ofReal_ne_zero_of_im_ne_zero hz
  have hcont : Continuous fun x : ℝ => (z - x)⁻¹ :=
    (continuous_const.sub Complex.continuous_ofReal).inv₀ hden
  have hint : HasSum (fun n : ℕ => ∫ θ in (0 : ℝ)..π,
        (sin θ : ℂ) * (m ^ (n + 1) * (sin ((n + 1 : ℕ) * θ) : ℂ)))
      (∫ θ in (0 : ℝ)..π, sin θ ^ 2 • (z - ((2 * cos θ : ℝ) : ℂ))⁻¹) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => ‖m‖ ^ (n + 1)) (fun n => ?_) (fun n => .of_forall fun θ _ => ?_)
      (.of_forall fun θ _ => ?_) intervalIntegrable_const (.of_forall fun θ _ => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real]
      refine (mul_le_of_le_one_left (by positivity) (abs_sin_le_one _)).trans ?_
      exact mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)
    · exact (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one (norm_nonneg _) hn)
    · have h := (hasSum_pow_mul_sin hm hn (θ := θ) (hden _)).mul_left (sin θ : ℂ)
      rwa [Complex.real_smul, Complex.ofReal_pow, sq, mul_assoc]
  have hterm : ∀ n : ℕ, ∫ θ in (0 : ℝ)..π,
      (sin θ : ℂ) * (m ^ (n + 1) * (sin ((n + 1 : ℕ) * θ) : ℂ))
      = if n = 0 then m * (π / 2 : ℝ) else 0 := fun n => by
    have h : ∀ θ : ℝ, (sin θ : ℂ) * (m ^ (n + 1) * (sin ((n + 1 : ℕ) * θ) : ℂ))
        = m ^ (n + 1) * ((sin θ * sin ((n + 1 : ℕ) * θ) : ℝ) : ℂ) := fun θ => by
      rw [Complex.ofReal_mul]
      ring
    simp only [h]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_sin_mul_sin_succ]
    split_ifs with h0
    · rw [h0, zero_add, pow_one]
    · rw [Complex.ofReal_zero, mul_zero]
  simp only [hterm] at hint
  rw [integral_semicircleMeasure_cos hcont, hint.unique (hasSum_ite_eq 0 _), Complex.real_smul]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 pi_ne_zero
  push_cast
  field_simp

/-- The quadratic `m² - z m + 1 = 0` has a root with `Im m · Im z < 0`. -/
theorem exists_semicircle_root {z : ℂ} (hz : z.im ≠ 0) :
    ∃ m : ℂ, m ^ 2 - z * m + 1 = 0 ∧ m.im * z.im < 0 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (z ^ 2 - 4) two_pos
  set w : ℂ := (z + s) / 2 with hw
  have hroot : w ^ 2 - z * w + 1 = 0 := by
    rw [hw]
    linear_combination hs / 4
  have hw0 : w ≠ 0 := fun h => by
    rw [h] at hroot
    simp at hroot
  have hzw : z = w + w⁻¹ := by
    field_simp
    linear_combination -hroot
  have himz : z.im = w.im * (1 - (Complex.normSq w)⁻¹) := by
    conv_lhs => rw [hzw, Complex.add_im, Complex.inv_im]
    ring
  have h1 : 1 - (Complex.normSq w)⁻¹ ≠ 0 := fun h => hz (by rw [himz, h, mul_zero])
  have h2 : w.im ≠ 0 := fun h => hz (by rw [himz, h, zero_mul])
  have hpos : 0 < w.im * w.im := mul_self_pos.2 h2
  rcases lt_or_gt_of_ne h1 with h | h
  · refine ⟨w, hroot, ?_⟩
    rw [himz, ← mul_assoc]
    exact mul_neg_of_pos_of_neg hpos h
  · refine ⟨w⁻¹, ?_, ?_⟩
    · field_simp
      linear_combination hroot
    · have hn : 0 < (Complex.normSq w)⁻¹ :=
        inv_pos.2 (Complex.normSq_pos.2 hw0)
      have e : (w⁻¹).im * z.im
          = -((w.im * w.im) * (Complex.normSq w)⁻¹ * (1 - (Complex.normSq w)⁻¹)) := by
        rw [Complex.inv_im, himz, div_eq_mul_inv]
        ring
      rw [e, neg_neg_iff_pos]
      exact mul_pos (mul_pos hpos hn) h

end PhysicsMath.Mathematics
