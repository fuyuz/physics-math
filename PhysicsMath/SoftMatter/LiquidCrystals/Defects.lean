module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Point defects of a two-dimensional nematic

The director of a nematic film is described by its angle `θ(r, φ)` in polar coordinates. Around a
defect the director turns by `2πs` on a full circle, where `s` is a multiple of `½` because the
director has no arrow. In the approximation of one elastic constant the energy on the ring
`a < r < R` is `(K/2) ∫∫ ((∂_r θ)² + (∂_φ θ/r)²) r dφ dr`. It is at least `πKs² log (R/a)`: the
energy of a defect grows with the square of its strength and logarithmically with the size of the
sample.

## Physical assumptions
The elastic energy of Oseen and Frank with equal constants in two dimensions, as an input.

## Main definitions
- `IsDefectAngle`: a director of winding number `s`
- `defectEnergy`

## Main results
- `le_defectEnergy`: `E ≥ πKs² log (R/a)`
- `defectEnergy_radial`: equality for `θ = sφ + const`

## Not covered
The core of the defect, unequal elastic constants, the interaction and the motion of defects.

## References
- C. W. Oseen, *The theory of liquid crystals*, Trans. Faraday Soc. **29**, 883 (1933)
- F. C. Frank, *On the theory of liquid crystals*, Discuss. Faraday Soc. **25**, 19 (1958)
-/

@[expose] public section

open Real MeasureTheory Set
open scoped Interval

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {θ : ℝ → ℝ → ℝ} {K a R s r φ : ℝ}

/-- A continuously differentiable director angle on the ring `a ≤ r ≤ R` that turns by `2πs` on
every circle. -/
structure IsDefectAngle (a R s : ℝ) (θ : ℝ → ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ 1 (Function.uncurry θ)
  winding : ∀ r ∈ Icc a R, θ r (2 * π) - θ r 0 = 2 * π * s

/-- The elastic energy `(K/2) ∫∫ ((∂_r θ)² + (∂_φ θ/r)²) r dφ dr` on the ring. -/
noncomputable def defectEnergy (K a R : ℝ) (θ : ℝ → ℝ → ℝ) : ℝ :=
  K / 2 * ∫ r in a..R, (∫ φ in (0 : ℝ)..2 * π,
    (deriv (fun r' => θ r' φ) r ^ 2 + (deriv (θ r) φ / r) ^ 2)) * r

private theorem hasDerivAt_fst (h : ContDiff ℝ 1 (Function.uncurry θ)) (r φ : ℝ) :
    HasDerivAt (fun r' => θ r' φ) (fderiv ℝ (Function.uncurry θ) (r, φ) (1, 0)) r := by
  have h1 : HasFDerivAt (Function.uncurry θ) (fderiv ℝ (Function.uncurry θ) (r, φ)) (r, φ) :=
    (h.differentiable one_ne_zero (r, φ)).hasFDerivAt
  exact h1.comp_hasDerivAt r ((hasDerivAt_id' r).prodMk (hasDerivAt_const r φ))

private theorem hasDerivAt_snd (h : ContDiff ℝ 1 (Function.uncurry θ)) (r φ : ℝ) :
    HasDerivAt (θ r) (fderiv ℝ (Function.uncurry θ) (r, φ) (0, 1)) φ := by
  have h1 : HasFDerivAt (Function.uncurry θ) (fderiv ℝ (Function.uncurry θ) (r, φ)) (r, φ) :=
    (h.differentiable one_ne_zero (r, φ)).hasFDerivAt
  exact h1.comp_hasDerivAt φ ((hasDerivAt_const φ r).prodMk (hasDerivAt_id' φ))

/-- **A defect of strength `s` costs at least `πKs² log (R/a)`.** -/
theorem le_defectEnergy (hK : 0 ≤ K) (ha : 0 < a) (haR : a ≤ R) (h : IsDefectAngle a R s θ) :
    π * K * s ^ 2 * log (R / a) ≤ defectEnergy K a R θ := by
  set D := fderiv ℝ (Function.uncurry θ) with hD
  have hDc : Continuous D := h.contDiff.continuous_fderiv one_ne_zero
  have h1 : ∀ r φ, deriv (fun r' => θ r' φ) r = D (r, φ) (1, 0) := fun r φ =>
    (hasDerivAt_fst h.contDiff r φ).deriv
  have h2 : ∀ r φ, deriv (θ r) φ = D (r, φ) (0, 1) := fun r φ =>
    (hasDerivAt_snd h.contDiff r φ).deriv
  have hc1 : Continuous fun p : ℝ × ℝ => D p (1, 0) := hDc.clm_apply continuous_const
  have hc2 : Continuous fun p : ℝ × ℝ => D p (0, 1) := hDc.clm_apply continuous_const
  set G : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, D (r, φ) (1, 0) ^ 2 with hG
  set H : ℝ → ℝ := fun r => ∫ φ in (0 : ℝ)..2 * π, D (r, φ) (0, 1) ^ 2 with hH
  have hGc : Continuous G :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r φ => D (r, φ) (1, 0) ^ 2)
      (by unfold Function.uncurry; fun_prop) 0 (2 * π)
  have hHc : Continuous H :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun r φ => D (r, φ) (0, 1) ^ 2)
      (by unfold Function.uncurry; fun_prop) 0 (2 * π)
  have hsplit : ∀ r, (∫ φ in (0 : ℝ)..2 * π,
      (deriv (fun r' => θ r' φ) r ^ 2 + (deriv (θ r) φ / r) ^ 2)) = G r + H r / r ^ 2 := by
    intro r
    have hi1 : Continuous fun φ => D (r, φ) (1, 0) ^ 2 := (hc1.comp (by fun_prop)).pow 2
    have hi2 : Continuous fun φ => D (r, φ) (0, 1) ^ 2 := (hc2.comp (by fun_prop)).pow 2
    simp only [h1, h2, div_pow]
    rw [intervalIntegral.integral_add (hi1.intervalIntegrable _ _)
      ((hi2.div_const _).intervalIntegrable _ _), intervalIntegral.integral_div]
  -- on every circle the angle turns by `2πs`
  have hcircle : ∀ r ∈ Icc a R, 2 * π * s ^ 2 ≤ H r := by
    intro r hr
    have hi : Continuous fun φ => D (r, φ) (0, 1) := hc2.comp (by fun_prop)
    have hint : ∫ φ in (0 : ℝ)..2 * π, D (r, φ) (0, 1) = 2 * π * s := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun φ _ => hasDerivAt_snd h.contDiff r φ) (hi.intervalIntegrable _ _), h.winding r hr]
    have h0 : 0 ≤ ∫ φ in (0 : ℝ)..2 * π, (D (r, φ) (0, 1) - s) ^ 2 :=
      intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _
    have he : (fun φ => (D (r, φ) (0, 1) - s) ^ 2)
        = fun φ => D (r, φ) (0, 1) ^ 2 - 2 * s * D (r, φ) (0, 1) + s ^ 2 := by
      funext φ
      ring
    have hi2 : Continuous fun φ => D (r, φ) (0, 1) ^ 2 := hi.pow 2
    have hi3 : Continuous fun φ => 2 * s * D (r, φ) (0, 1) := continuous_const.mul hi
    rw [he, intervalIntegral.integral_add, intervalIntegral.integral_sub,
      intervalIntegral.integral_const_mul, hint, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at h0
    · simp only [hH]
      linarith
    · exact hi2.intervalIntegrable _ _
    · exact hi3.intervalIntegrable _ _
    · exact (hi2.sub hi3).intervalIntegrable _ _
    · exact continuous_const.intervalIntegrable _ _
  have hpos : ∀ r ∈ uIcc a R, r ≠ 0 := fun r hr => by
    rw [uIcc_of_le haR] at hr
    exact (ha.trans_le hr.1).ne'
  have hlow : IntervalIntegrable (fun r => 2 * π * s ^ 2 * r⁻¹) volume a R :=
    (continuousOn_const.mul (continuousOn_inv₀.mono hpos)).intervalIntegrable
  have hup : IntervalIntegrable (fun r => (G r + H r / r ^ 2) * r) volume a R := by
    refine ContinuousOn.intervalIntegrable ?_
    exact (hGc.continuousOn.add (hHc.continuousOn.div (continuousOn_pow 2)
      fun r hr => pow_ne_zero 2 (hpos r hr))).mul continuousOn_id
  have hmono := intervalIntegral.integral_mono_on haR hlow hup fun r hr => by
    have hr0 : 0 < r := ha.trans_le hr.1
    have h3 : 0 ≤ G r := intervalIntegral.integral_nonneg two_pi_pos.le fun _ _ => sq_nonneg _
    have h4 : (G r + H r / r ^ 2) * r = G r * r + H r * r⁻¹ := by
      field_simp
    rw [h4]
    have h5 := mul_le_mul_of_nonneg_right (hcircle r hr) (inv_nonneg.2 hr0.le)
    exact h5.trans (le_add_of_nonneg_left (mul_nonneg h3 hr0.le))
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le haR)] at hmono
  have h6 := mul_le_mul_of_nonneg_left hmono (div_nonneg hK zero_le_two)
  simp only [defectEnergy, hsplit]
  linarith

theorem isDefectAngle_radial (a R s c : ℝ) : IsDefectAngle a R s fun _ φ => s * φ + c := by
  refine ⟨?_, fun _ _ => by ring⟩
  exact (contDiff_const.mul contDiff_snd).add contDiff_const

/-- **The defect with a director that turns uniformly** has the least energy. -/
theorem defectEnergy_radial (ha : 0 < a) (haR : a ≤ R) (K s c : ℝ) :
    defectEnergy K a R (fun _ φ => s * φ + c) = π * K * s ^ 2 * log (R / a) := by
  have h1 : ∀ φ : ℝ, deriv (fun x => s * x + c) φ = s := fun φ =>
    ((((hasDerivAt_id' φ).const_mul s).add_const c).congr_deriv (mul_one s)).deriv
  have h2 : ∀ r ∈ uIcc a R, (∫ φ in (0 : ℝ)..2 * π,
      (deriv (fun _ : ℝ => s * φ + c) r ^ 2 + (deriv (fun x => s * x + c) φ / r) ^ 2)) * r
        = 2 * π * s ^ 2 * r⁻¹ := by
    intro r hr
    rw [uIcc_of_le haR] at hr
    have hr0 := (ha.trans_le hr.1).ne'
    simp only [h1, deriv_const, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_add, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp
  rw [defectEnergy, intervalIntegral.integral_congr h2, intervalIntegral.integral_const_mul,
    integral_inv_of_pos ha (ha.trans_le haR)]
  ring

end PhysicsMath.SoftMatter.LiquidCrystals
