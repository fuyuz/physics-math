module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Integrals of holomorphic functions along horizontal lines

Cauchy's theorem for the integrals over two horizontal lines `Im z = y₁, y₂`, for functions whose
integrals over the vertical sides of long rectangles vanish. Pure analysis; no physical assumption
is used.

## Main results
- `integral_horizontal_eq_of_differentiableOn`: without singularities the two integrals are equal
- `integral_horizontal_sub_eq_of_pole`: with a pole `c₂/z² + c₁/z` between the lines `Im z = ±δ`
  they differ by `2π i c₁`
-/

@[expose] public section

open scoped Topology Interval Real
open Filter Set MeasureTheory Complex

namespace PhysicsMath.Mathematics

/-- The integral of `f` along the boundary of the rectangle `[-R, R] × [y₁, y₂]`. -/
private noncomputable def boundaryIntegral (f : ℂ → ℂ) (y₁ y₂ R : ℝ) : ℂ :=
  (∫ x in -R..R, f (x + y₁ * I)) - (∫ x in -R..R, f (x + y₂ * I))
    + I * (∫ y in y₁..y₂, f (R + y * I)) - I * ∫ y in y₁..y₂, f ((-R : ℝ) + y * I)

/-- In the limit of long rectangles the boundary integral is the difference of the integrals over
the two lines. -/
private theorem tendsto_boundaryIntegral {f : ℂ → ℂ} {y₁ y₂ : ℝ}
    (h₁ : Integrable fun x : ℝ => f (x + y₁ * I)) (h₂ : Integrable fun x : ℝ => f (x + y₂ * I))
    (hr : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, f (R + y * I)) atTop (𝓝 0))
    (hl : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, f ((-R : ℝ) + y * I)) atTop (𝓝 0)) :
    Tendsto (boundaryIntegral f y₁ y₂) atTop
      (𝓝 ((∫ x : ℝ, f (x + y₁ * I)) - ∫ x : ℝ, f (x + y₂ * I))) := by
  have h := (((intervalIntegral_tendsto_integral h₁ tendsto_neg_atTop_atBot tendsto_id).sub
    (intervalIntegral_tendsto_integral h₂ tendsto_neg_atTop_atBot tendsto_id)).add
    (hr.const_mul I)).sub (hl.const_mul I)
  simp only [mul_zero, add_zero, sub_zero, id_eq] at h
  refine h.congr fun R => ?_
  simp only [boundaryIntegral]

/-- **Cauchy's theorem between two horizontal lines.** -/
theorem integral_horizontal_eq_of_differentiableOn {f : ℂ → ℂ} {y₁ y₂ : ℝ}
    (hf : DifferentiableOn ℂ f (im ⁻¹' [[y₁, y₂]]))
    (h₁ : Integrable fun x : ℝ => f (x + y₁ * I)) (h₂ : Integrable fun x : ℝ => f (x + y₂ * I))
    (hr : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, f (R + y * I)) atTop (𝓝 0))
    (hl : Tendsto (fun R : ℝ => ∫ y in y₁..y₂, f ((-R : ℝ) + y * I)) atTop (𝓝 0)) :
    ∫ x : ℝ, f (x + y₁ * I) = ∫ x : ℝ, f (x + y₂ * I) := by
  have h0 : ∀ R : ℝ, boundaryIntegral f y₁ y₂ R = 0 := fun R => by
    have h := integral_boundary_rect_eq_zero_of_differentiableOn f ((-R : ℝ) + y₁ * I)
      (R + y₂ * I) (hf.mono fun z hz => by
        have := hz.2
        simpa using this)
    simpa [boundaryIntegral, smul_eq_mul] using h
  have h := tendsto_boundaryIntegral h₁ h₂ hr hl
  rw [funext h0] at h
  exact sub_eq_zero.1 (tendsto_nhds_unique h tendsto_const_nhds)

private theorem ne_zero_of_im {z : ℂ} (h : z.im ≠ 0) : z ≠ 0 := fun h0 => h (by rw [h0, zero_im])

private theorem ne_zero_of_re {z : ℂ} (h : z.re ≠ 0) : z ≠ 0 := fun h0 => h (by rw [h0, zero_re])

private theorem add_mul_I_ne_zero_of_im {y : ℝ} (hy : y ≠ 0) (x : ℝ) : (x : ℂ) + y * I ≠ 0 :=
  ne_zero_of_im (by simpa using hy)

private theorem add_mul_I_ne_zero_of_re {x : ℝ} (hx : x ≠ 0) (y : ℝ) : (x : ℂ) + y * I ≠ 0 :=
  ne_zero_of_re (by simpa using hx)

private theorem continuous_inv_horizontal {y : ℝ} (hy : y ≠ 0) :
    Continuous fun x : ℝ => ((x : ℂ) + y * I)⁻¹ :=
  (by fun_prop : Continuous fun x : ℝ => (x : ℂ) + y * I).inv₀ (add_mul_I_ne_zero_of_im hy)

private theorem continuous_inv_vertical {x : ℝ} (hx : x ≠ 0) :
    Continuous fun y : ℝ => ((x : ℂ) + y * I)⁻¹ :=
  (by fun_prop : Continuous fun y : ℝ => (x : ℂ) + y * I).inv₀ (add_mul_I_ne_zero_of_re hx)

/-- The boundary integral of `1/z²` around the origin vanishes: `-1/z` is a primitive. -/
private theorem boundaryIntegral_inv_sq {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    boundaryIntegral (fun z => (z ^ 2)⁻¹) (-δ) δ R = 0 := by
  have hz := fun (x y : ℝ) (hy : y ≠ 0) => add_mul_I_ne_zero_of_im hy x
  have hz' := fun (x y : ℝ) (hx : x ≠ 0) => add_mul_I_ne_zero_of_re hx y
  have hsq : ∀ w : ℂ, (w ^ 2)⁻¹ = w⁻¹ ^ 2 := fun w => by rw [inv_pow]
  have hx2 : ∀ y : ℝ, y ≠ 0 → ∫ x in -R..R, (((x : ℂ) + y * I) ^ 2)⁻¹
      = ((-R : ℝ) + y * I)⁻¹ - ((R : ℂ) + y * I)⁻¹ := fun y hy => by
    have hd : ∀ x : ℝ, HasDerivAt (fun x : ℝ => -((x : ℂ) + y * I)⁻¹)
        ((((x : ℂ) + y * I) ^ 2)⁻¹) x := fun x => by
      have h := ((hasDerivAt_inv (hz x y hy)).comp x
        ((ofRealCLM.hasDerivAt (x := x)).add_const (y * I))).neg
      refine h.congr_deriv ?_
      simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)]
    · ring
    · simp only [hsq]
      exact ((continuous_inv_horizontal hy).pow 2).intervalIntegrable _ _
  have hy2 : ∀ x : ℝ, x ≠ 0 → I * ∫ y in -δ..δ, (((x : ℂ) + y * I) ^ 2)⁻¹
      = ((x : ℂ) + (-δ : ℝ) * I)⁻¹ - ((x : ℂ) + δ * I)⁻¹ := fun x hx => by
    have hd : ∀ y : ℝ, HasDerivAt (fun y : ℝ => -((x : ℂ) + y * I)⁻¹)
        (I * (((x : ℂ) + y * I) ^ 2)⁻¹) y := fun y => by
      have h := ((hasDerivAt_inv (hz' x y hx)).comp y
        (((ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add (x : ℂ))).neg
      refine h.congr_deriv ?_
      simp [mul_comm]
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y)]
    · ring
    · simp only [hsq]
      exact (continuous_const.mul ((continuous_inv_vertical hx).pow 2)).intervalIntegrable _ _
  rw [boundaryIntegral, hx2 _ (neg_ne_zero.2 hδ.ne'), hx2 _ hδ.ne']
  linear_combination hy2 R hR.ne' - hy2 (-R) (neg_ne_zero.2 hR.ne')

/-- The boundary integral of `1/z` around the origin is `2π i`. -/
private theorem boundaryIntegral_inv {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    boundaryIntegral (fun z => z⁻¹) (-δ) δ R = 2 * π * I := by
  have hz := fun (x y : ℝ) (hy : y ≠ 0) => add_mul_I_ne_zero_of_im hy x
  have hz' := fun (x y : ℝ) (hx : x ≠ 0) => add_mul_I_ne_zero_of_re hx y
  have hx1 : (∫ x in -R..R, ((x : ℂ) + (-δ : ℝ) * I)⁻¹) - ∫ x in -R..R, ((x : ℂ) + δ * I)⁻¹
      = 4 * I * Real.arctan (R / δ) := by
    have e : ∀ x : ℝ, ((x : ℂ) + (-δ : ℝ) * I)⁻¹ - ((x : ℂ) + δ * I)⁻¹
        = 2 * I * δ * (((δ ^ 2 + x ^ 2)⁻¹ : ℝ) : ℂ) := fun x => by
      have h : ((x : ℂ) + (-δ : ℝ) * I) * ((x : ℂ) + δ * I) = ((δ ^ 2 + x ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (-(δ : ℂ) ^ 2) * I_sq
      rw [inv_sub_inv (hz x _ (neg_ne_zero.2 hδ.ne')) (hz x _ hδ.ne'), h, ofReal_inv]
      push_cast
      ring
    rw [← intervalIntegral.integral_sub
      ((continuous_inv_horizontal (neg_ne_zero.2 hδ.ne')).intervalIntegrable _ _)
      ((continuous_inv_horizontal hδ.ne').intervalIntegrable _ _)]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_inv_sq_add_sq hδ.ne', neg_div, Real.arctan_neg]
    have h1 : (δ : ℂ) ≠ 0 := ofReal_ne_zero.2 hδ.ne'
    push_cast
    field_simp
    ring
  have hy1 : I * (∫ y in -δ..δ, ((R : ℂ) + y * I)⁻¹)
        - I * ∫ y in -δ..δ, (((-R : ℝ) : ℂ) + y * I)⁻¹
      = 4 * I * Real.arctan (δ / R) := by
    have e : ∀ y : ℝ, ((R : ℂ) + y * I)⁻¹ - (((-R : ℝ) : ℂ) + y * I)⁻¹
        = 2 * R * (((R ^ 2 + y ^ 2)⁻¹ : ℝ) : ℂ) := fun y => by
      have h : ((R : ℂ) + y * I) * (((-R : ℝ) : ℂ) + y * I) = -((R ^ 2 + y ^ 2 : ℝ) : ℂ) := by
        push_cast
        linear_combination (y : ℂ) ^ 2 * I_sq
      rw [inv_sub_inv (hz' R y hR.ne') (hz' _ y (neg_ne_zero.2 hR.ne')), h, ofReal_inv, div_neg,
        div_eq_mul_inv, ← neg_mul]
      push_cast
      ring
    rw [← mul_sub, ← intervalIntegral.integral_sub
      ((continuous_inv_vertical hR.ne').intervalIntegrable _ _)
      ((continuous_inv_vertical (neg_ne_zero.2 hR.ne')).intervalIntegrable _ _)]
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_inv_sq_add_sq hR.ne', neg_div, Real.arctan_neg]
    have h1 : (R : ℂ) ≠ 0 := ofReal_ne_zero.2 hR.ne'
    push_cast
    field_simp
    ring
  have harc : Real.arctan (R / δ) + Real.arctan (δ / R) = π / 2 := by
    rw [← inv_div, Real.arctan_inv_of_pos (div_pos hδ hR)]
    ring
  have harc' : (Real.arctan (R / δ) : ℂ) + Real.arctan (δ / R) = π / 2 := by exact_mod_cast harc
  rw [boundaryIntegral]
  linear_combination hx1 + hy1 + 4 * I * harc'

/-- The boundary integral of `c₂/z² + c₁/z` around the origin is `2π i c₁`. -/
private theorem boundaryIntegral_principal (c₂ c₁ : ℂ) {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    boundaryIntegral (fun z => c₂ * (z ^ 2)⁻¹ + c₁ * z⁻¹) (-δ) δ R = 2 * π * I * c₁ := by
  have hsplit : ∀ {a b : ℝ} {p : ℝ → ℂ}, (∀ t, p t ≠ 0) → Continuous p →
      ∫ t in a..b, (c₂ * (p t ^ 2)⁻¹ + c₁ * (p t)⁻¹)
        = c₂ * (∫ t in a..b, (p t ^ 2)⁻¹) + c₁ * ∫ t in a..b, (p t)⁻¹ := fun {a b p} h0 hp => by
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    · exact (continuous_const.mul ((hp.pow 2).inv₀ fun t =>
        pow_ne_zero 2 (h0 t))).intervalIntegrable _ _
    · exact (continuous_const.mul (hp.inv₀ h0)).intervalIntegrable _ _
  have h : boundaryIntegral (fun z => c₂ * (z ^ 2)⁻¹ + c₁ * z⁻¹) (-δ) δ R
      = c₂ * boundaryIntegral (fun z => (z ^ 2)⁻¹) (-δ) δ R
        + c₁ * boundaryIntegral (fun z => z⁻¹) (-δ) δ R := by
    simp only [boundaryIntegral]
    rw [hsplit (add_mul_I_ne_zero_of_im (neg_ne_zero.2 hδ.ne')) (by fun_prop),
      hsplit (add_mul_I_ne_zero_of_im hδ.ne') (by fun_prop),
      hsplit (add_mul_I_ne_zero_of_re hR.ne') (by fun_prop),
      hsplit (add_mul_I_ne_zero_of_re (neg_ne_zero.2 hR.ne')) (by fun_prop)]
    ring
  rw [h, boundaryIntegral_inv_sq hδ hR, boundaryIntegral_inv hδ hR]
  ring

/-- **A pole between two horizontal lines.** If `f = c₂/z² + c₁/z + H` with `H` holomorphic on the
strip `|Im z| ≤ δ`, then the integral of `f` along `Im z = -δ` exceeds that along `Im z = δ` by
`2π i c₁`. -/
theorem integral_horizontal_sub_eq_of_pole {f H : ℂ → ℂ} {c₂ c₁ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hH : DifferentiableOn ℂ H (im ⁻¹' Icc (-δ) δ))
    (hf : ∀ z : ℂ, z.im ∈ Icc (-δ) δ → z ≠ 0 → f z = c₂ * (z ^ 2)⁻¹ + c₁ * z⁻¹ + H z)
    (h₁ : Integrable fun x : ℝ => f (x + (-δ : ℝ) * I))
    (h₂ : Integrable fun x : ℝ => f (x + δ * I))
    (hr : Tendsto (fun R : ℝ => ∫ y in -δ..δ, f (R + y * I)) atTop (𝓝 0))
    (hl : Tendsto (fun R : ℝ => ∫ y in -δ..δ, f ((-R : ℝ) + y * I)) atTop (𝓝 0)) :
    (∫ x : ℝ, f (x + (-δ : ℝ) * I)) - ∫ x : ℝ, f (x + δ * I) = 2 * π * I * c₁ := by
  have hδ' : -δ ≤ δ := by linarith
  have h0 : ∀ R : ℝ, 0 < R → boundaryIntegral f (-δ) δ R = 2 * π * I * c₁ := fun R hR => by
    set p : ℂ → ℂ := fun z => c₂ * (z ^ 2)⁻¹ + c₁ * z⁻¹ with hp
    have hrect : boundaryIntegral H (-δ) δ R = 0 := by
      have h := integral_boundary_rect_eq_zero_of_differentiableOn H
        ((-R : ℝ) + (-δ : ℝ) * I) (R + δ * I) (hH.mono fun z hz => by
          have := hz.2
          simpa [uIcc_of_le hδ'] using this)
      simpa [boundaryIntegral, smul_eq_mul] using h
    have hsplit : ∀ {a b : ℝ} {q : ℝ → ℂ}, a ≤ b → Continuous q → (∀ t, q t ≠ 0) →
        (∀ t ∈ Icc a b, (q t).im ∈ Icc (-δ) δ) →
        ∫ t in a..b, f (q t) = (∫ t in a..b, p (q t)) + ∫ t in a..b, H (q t) :=
      fun {a b q} hab hq hq0 hqim => by
      have hip : IntervalIntegrable (fun t => p (q t)) volume a b :=
        ((continuous_const.mul ((hq.pow 2).inv₀ fun t => pow_ne_zero 2 (hq0 t))).add
          (continuous_const.mul (hq.inv₀ hq0))).intervalIntegrable _ _
      have hiH : IntervalIntegrable (fun t => H (q t)) volume a b := by
        refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hab]
        exact hH.continuousOn.comp hq.continuousOn hqim
      rw [← intervalIntegral.integral_add hip hiH]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hab] at ht
      exact hf _ (hqim t ht) (hq0 t)
    have hx : ∀ y : ℝ, y ≠ 0 → y ∈ Icc (-δ) δ → ∫ x in -R..R, f (x + y * I)
        = (∫ x in -R..R, p (x + y * I)) + ∫ x in -R..R, H (x + y * I) := fun y hy hyI =>
      hsplit (by linarith) (by fun_prop) (fun x => ne_zero_of_im (by simpa using hy))
        fun x _ => by simpa using hyI
    have hy : ∀ x : ℝ, x ≠ 0 → ∫ y in -δ..δ, f (x + y * I)
        = (∫ y in -δ..δ, p (x + y * I)) + ∫ y in -δ..δ, H (x + y * I) := fun x hx =>
      hsplit hδ' (by fun_prop) (fun y => ne_zero_of_re (by simpa using hx))
        fun y hy => by simpa using hy
    have e : boundaryIntegral f (-δ) δ R
        = boundaryIntegral p (-δ) δ R + boundaryIntegral H (-δ) δ R := by
      simp only [boundaryIntegral]
      rw [hx _ (neg_ne_zero.2 hδ.ne') (left_mem_Icc.2 hδ'), hx _ hδ.ne' (right_mem_Icc.2 hδ'),
        hy _ hR.ne', hy _ (neg_ne_zero.2 hR.ne')]
      ring
    rw [e, hrect, add_zero]
    exact boundaryIntegral_principal c₂ c₁ hδ hR
  have h := tendsto_boundaryIntegral h₁ h₂ hr hl
  refine tendsto_nhds_unique h (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with R hR
  exact (h0 R hR).symm

end PhysicsMath.Mathematics
