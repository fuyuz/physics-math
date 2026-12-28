module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The sines are a Hilbert basis of `L²(0, L)`

The functions `√(2/L) sin((n+1)πx/L)`, `n ∈ ℕ`, are orthonormal and complete. Completeness
follows from Parseval's identity for the odd extension to `(-L, L)`. No physical assumption is
used.

## Main definitions
- `sineMode L n`, `sineBasis L hL`

## Main results
- `integral_sin_mul_sin`: orthogonality
- `ae_eq_zero_of_integral_sin_eq_zero`: **completeness**
-/

@[expose] public section

open MeasureTheory Set Real Complex
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {L : ℝ}

/-- The function `√(2/L) sin((n+1)πx/L)`. -/
noncomputable def sineMode (L : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  (√(2 / L) * Real.sin ((n + 1) * π * x / L) : ℝ)

theorem continuous_sineMode (L : ℝ) (n : ℕ) : Continuous (sineMode L n) := by
  unfold sineMode
  fun_prop

private theorem integral_cos_int (hL : 0 < L) (k : ℤ) :
    ∫ x in (0 : ℝ)..L, Real.cos (k * π * x / L) = if k = 0 then L else 0 := by
  split_ifs with h
  · simp [h]
  · have hc : (k : ℝ) * π / L ≠ 0 :=
      div_ne_zero (mul_ne_zero (Int.cast_ne_zero.2 h) pi_ne_zero) hL.ne'
    have e : ∀ x : ℝ, Real.cos (k * π * x / L) = Real.cos (k * π / L * x) := fun x => by
      ring_nf
    simp only [e]
    rw [intervalIntegral.integral_comp_mul_left _ hc, integral_cos, mul_zero, Real.sin_zero,
      sub_zero, div_mul_cancel₀ _ hL.ne', Real.sin_int_mul_pi, smul_zero]

/-- **Orthogonality of the sines** on `(0, L)`. -/
theorem integral_sin_mul_sin (hL : 0 < L) (n k : ℕ) :
    ∫ x in (0 : ℝ)..L, Real.sin ((n + 1) * π * x / L) * Real.sin ((k + 1) * π * x / L)
      = if n = k then L / 2 else 0 := by
  have e : ∀ x : ℝ, Real.sin ((n + 1) * π * x / L) * Real.sin ((k + 1) * π * x / L)
      = (Real.cos (((n - k : ℤ) : ℝ) * π * x / L)
        - Real.cos (((n + k + 2 : ℤ) : ℝ) * π * x / L)) / 2 := fun x => by
    have h1 : ((n - k : ℤ) : ℝ) * π * x / L = (n + 1) * π * x / L - (k + 1) * π * x / L := by
      push_cast
      ring
    have h2 : ((n + k + 2 : ℤ) : ℝ) * π * x / L
        = (n + 1) * π * x / L + (k + 1) * π * x / L := by
      push_cast
      ring
    rw [h1, h2, Real.cos_sub, Real.cos_add]
    ring
  simp only [e]
  have c : ∀ j : ℤ, IntervalIntegrable (fun x => Real.cos (j * π * x / L)) volume 0 L :=
    fun j => (by fun_prop : Continuous fun x : ℝ => Real.cos (j * π * x / L)).intervalIntegrable
      _ _
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub (c _) (c _),
    integral_cos_int hL, integral_cos_int hL,
    ite_eq_right (show ((n : ℤ) + k + 2) ≠ 0 by omega), sub_zero]
  by_cases h : n = k
  · rw [ite_eq_left h, ite_eq_left (show (n : ℤ) - k = 0 by omega)]
  · rw [ite_eq_right h, ite_eq_right (show (n : ℤ) - k ≠ 0 by omega), zero_div]

/-- **Completeness of the sines**: a square integrable function on `(0, L)` whose integrals with
all sines vanish is zero almost everywhere. -/
theorem ae_eq_zero_of_integral_sin_eq_zero (hL : 0 < L) {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 L)))
    (h : ∀ n : ℕ, ∫ x in (0 : ℝ)..L, (Real.sin ((n + 1) * π * x / L) : ℂ) * g x = 0) :
    g =ᵐ[volume.restrict (Ioc 0 L)] 0 := by
  set G : ℝ → ℂ := (Ioc 0 L).indicator g with hG
  have hGm : MemLp G 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet).2 hg
  set f : ℝ → ℂ := fun x => G x - G (-x) with hf
  have hfm : MemLp f 2 volume :=
    hGm.sub (hGm.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ)))
  have hLL : -L < L := by linarith
  have h0 : (-L : ℝ) ≤ 0 := by linarith
  -- integrals against the odd extension
  have odd : ∀ e : ℝ → ℂ, Continuous e → ∫ x in (-L)..L, e x * f x
      = ∫ x in (0 : ℝ)..L, (e x - e (-x)) * g x := by
    intro e he
    have i1 : ∀ e : ℝ → ℂ, Continuous e → ∀ F : ℝ → ℂ, MemLp F 2 volume →
        IntervalIntegrable (fun x => e x * F x) volume (-L) L := fun e he F hF =>
      by
        have : IntervalIntegrable F volume (-L) L := by
          rw [intervalIntegrable_iff]
          have : IsFiniteMeasure (volume.restrict (uIoc (-L) L)) := by
            rw [uIoc]
            infer_instance
          exact (hF.restrict _).integrable one_le_two
        exact this.continuousOn_mul he.continuousOn
    have hGn : MemLp (fun x => G (-x)) 2 volume :=
      hGm.comp_measurePreserving (Measure.measurePreserving_neg (volume : Measure ℝ))
    have flip : ∫ x in (-L)..L, e x * G (-x) = ∫ x in (-L)..L, e (-x) * G x := by
      have := intervalIntegral.integral_comp_neg (a := -L) (b := L) fun y => e (-y) * G y
      simpa using this
    simp only [hf, mul_sub]
    rw [intervalIntegral.integral_sub (i1 e he G hGm) (i1 e he _ hGn), flip,
      ← intervalIntegral.integral_sub (i1 e he G hGm) (i1 _ (by fun_prop) G hGm)]
    have zero : ∫ x in (-L)..0, (e x * G x - e (-x) * G x) = 0 := by
      refine intervalIntegral.integral_zero_ae (Filter.Eventually.of_forall fun x hx => ?_)
      rw [uIoc_of_le h0] at hx
      have : G x = 0 := indicator_of_notMem (fun m : x ∈ Ioc 0 L => not_lt.2 hx.2 m.1) _
      rw [this, mul_zero, mul_zero, sub_zero]
    have int : ∀ a b : ℝ, uIcc a b ⊆ uIcc (-L) L →
        IntervalIntegrable (fun x => e x * G x - e (-x) * G x) volume a b := fun a b hab =>
      ((i1 e he G hGm).sub (i1 _ (by fun_prop) G hGm)).mono_set hab
    have m0 : (0 : ℝ) ∈ uIcc (-L) L := by
      rw [uIcc_of_le hLL.le]
      exact ⟨h0, hL.le⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (int (-L) 0 (uIcc_subset_uIcc left_mem_uIcc m0))
      (int 0 L (uIcc_subset_uIcc m0 right_mem_uIcc)), zero, zero_add]
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun x hx => ?_)
    rw [uIoc_of_le hL.le] at hx
    have : G x = g x := indicator_of_mem hx _
    rw [this, sub_mul]
  have coeff : ∀ n : ℤ, AddCircle.fourierCoeffOn hLL f n = 0 := by
    intro n
    have hw : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (L - -L))
        = Complex.exp (-(n * π * x / L : ℝ) * I) := fun x => by
      rw [AddCircle.fourier_coe_apply]
      congr 1
      have : (L : ℂ) ≠ 0 := ofReal_ne_zero.2 hL.ne'
      push_cast
      field_simp
      ring
    have sines : ∀ m : ℤ, ∫ x in (0 : ℝ)..L, (Real.sin (m * π * x / L) : ℂ) * g x = 0 := by
      have nat : ∀ j : ℕ, ∫ x in (0 : ℝ)..L, (Real.sin (j * π * x / L) : ℂ) * g x = 0 := by
        rintro (_ | j)
        · simp
        · simpa using h j
      intro m
      obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg m
      · simpa using nat j
      · simp only [Int.cast_neg, Int.cast_natCast, neg_mul, neg_div, Real.sin_neg, ofReal_neg,
          intervalIntegral.integral_neg, nat j, neg_zero]
    have two : ∀ x : ℝ, Complex.exp (-(n * π * x / L : ℝ) * I)
        - Complex.exp (-(n * π * (-x : ℝ) / L : ℝ) * I)
        = -2 * I * (Real.sin (n * π * x / L) : ℂ) := fun x => by
      have e : (n * π * (-x) / L : ℝ) = -(n * π * x / L) := by ring
      rw [e, ofReal_sin, Complex.sin, ofReal_neg, neg_neg]
      linear_combination (Complex.exp (-((n * π * x / L : ℝ) : ℂ) * I)
        - Complex.exp (((n * π * x / L : ℝ) : ℂ) * I)) * I_sq
    rw [AddCircle.fourierCoeffOn_eq_integral]
    simp only [hw, smul_eq_mul]
    rw [odd _ (by fun_prop)]
    simp only [two, mul_assoc (-2 * I : ℂ)]
    rw [intervalIntegral.integral_const_mul, sines n, mul_zero, smul_zero]
  have hfr : MemLp f 2 (volume.restrict (Ioc (-L) L)) := hfm.restrict _
  have parseval := AddCircle.hasSum_sq_fourierCoeffOn hLL hfr
  simp only [coeff, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at parseval
  have int0 : ∫ x in (-L)..L, ‖f x‖ ^ 2 = 0 := by
    have := parseval.unique hasSum_zero
    exact (smul_eq_zero.1 this).resolve_left (inv_ne_zero (sub_ne_zero.2 hLL.ne'))
  rw [intervalIntegral.integral_of_le hLL.le, integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
    ((memLp_two_iff_integrable_sq_norm hfr.aestronglyMeasurable).1 hfr)] at int0
  have sub : Ioc (0 : ℝ) L ⊆ Ioc (-L) L := Ioc_subset_Ioc_left h0
  filter_upwards [ae_restrict_of_ae_restrict_of_subset sub int0,
    ae_restrict_mem measurableSet_Ioc] with x hx hxm
  have h1 : G x = g x := indicator_of_mem hxm _
  have h2 : G (-x) = 0 := indicator_of_notMem (fun m : -x ∈ Ioc 0 L => by linarith [m.1, hxm.1]) _
  simpa [hf, h1, h2] using hx

theorem memLp_sineMode (n : ℕ) :
    MemLp (sineMode L n) 2 (volume.restrict (Ioc 0 L)) := by
  refine MemLp.of_bound (continuous_sineMode L n).aestronglyMeasurable (√(2 / L))
    (Filter.Eventually.of_forall fun x => ?_)
  rw [sineMode, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_sin_le_one _)

/-- The sine mode as an element of `L²(0, L)`. -/
noncomputable def sineVector (L : ℝ) (n : ℕ) : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L)) :=
  (memLp_sineMode (L := L) n).toLp _

private theorem inner_sineVector (hL : 0 < L) (n : ℕ)
    (g : Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L))) :
    ⟪sineVector L n, g⟫_ℂ
      = √(2 / L) * ∫ x in (0 : ℝ)..L, (Real.sin ((n + 1) * π * x / L) : ℂ) * g x := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hL.le, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_sineMode (L := L) n).coeFn_toLp] with x hx
  rw [sineVector, hx, RCLike.inner_apply, sineMode, conj_ofReal, ofReal_mul]
  ring

theorem orthonormal_sineVector (hL : 0 < L) : Orthonormal ℂ (sineVector L) := by
  refine orthonormal_iff_ite.2 fun n k => ?_
  have e : ∫ x in (0 : ℝ)..L, (Real.sin ((n + 1) * π * x / L) : ℂ) * sineVector L k x
      = ∫ x in (0 : ℝ)..L, ((√(2 / L) * (Real.sin ((n + 1) * π * x / L)
        * Real.sin ((k + 1) * π * x / L)) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_sineMode (L := L) k).coeFn_toLp] with x hx
    rw [sineVector, hx, sineMode]
    push_cast
    ring
  rw [inner_sineVector hL, e, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul, integral_sin_mul_sin hL, ← ofReal_mul, ← mul_assoc,
    Real.mul_self_sqrt (by positivity)]
  split_ifs with h
  · have : 2 / L * (L / 2) = 1 := by field_simp
    rw [this, ofReal_one]
  · rw [mul_zero, ofReal_zero]

private theorem orthogonal_span_sineVector (hL : 0 < L) :
    (Submodule.span ℂ (range (sineVector L)))ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro g hg
  refine Lp.ext ?_
  refine (ae_eq_zero_of_integral_sin_eq_zero hL (Lp.memLp g) fun n => ?_).trans
    (Lp.coeFn_zero _ _ _).symm
  have hi : ⟪sineVector L n, g⟫_ℂ = 0 :=
    Submodule.inner_right_of_mem_orthogonal
      (Submodule.subset_span (mem_range_self (f := sineVector L) n)) hg
  rw [inner_sineVector hL] at hi
  exact (mul_eq_zero.1 hi).resolve_left
    (ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by positivity)))

/-- **The sines are a Hilbert basis** of `L²(0, L)`. -/
noncomputable def sineBasis (L : ℝ) (hL : 0 < L) :
    HilbertBasis ℕ ℂ (Lp ℂ 2 (volume.restrict (Ioc (0 : ℝ) L))) :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_sineVector hL)
    (by exact orthogonal_span_sineVector hL)

theorem sineBasis_apply (hL : 0 < L) (n : ℕ) : sineBasis L hL n = sineVector L n :=
  congrFun (HilbertBasis.coe_mkOfOrthogonalEqBot _ _) n

end PhysicsMath.Mathematics
