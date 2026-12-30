module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The integral `∫_X^1 x^{3/2} (1 - x³)^{-1/2} dx`

The integrand is singular at `x = 1`. With `x = (1 - s²)²` it becomes a smooth function of `s`,
and the integral is defined in this form. Pure analysis; no physical assumption is used.

## Main definitions
- `collapseIntegral X`

## Main results
- `hasDerivAt_collapseIntegral`, `continuousOn_collapseIntegral`, `strictAntiOn_collapseIntegral`
- `collapseIntegral_eq_integral`: it is the integral in the title
- `collapseIntegral_zero_bounds`: `0.91 < √(3/2) ∫₀¹ x^{3/2} (1 - x³)^{-1/2} dx < 0.92`
-/

@[expose] public section

open Set Real MeasureTheory
open scoped Interval

namespace PhysicsMath.Mathematics

/-- The polynomial `(1 + t)(1 + t² + t⁴) = (1 - t⁶)/(1 - t)`. -/
def collapsePoly (t : ℝ) : ℝ := (1 + t) * (1 + t ^ 2 + t ^ 4)

/-- The integrand in the variable `s`, with `x = (1 - s²)²`. -/
noncomputable def collapseWeight (s : ℝ) : ℝ :=
  4 * (1 - s ^ 2) ^ 4 / √(collapsePoly (1 - s ^ 2))

/-- The integral `∫_X^1 x^{3/2} (1 - x³)^{-1/2} dx` (`collapseIntegral_eq_integral`). -/
noncomputable def collapseIntegral (X : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..√(1 - √X), collapseWeight s

private theorem sq_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 1 - s ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.2 (pow_le_one₀ hs.1 hs.2), sub_le_self _ (sq_nonneg _)⟩

private theorem poly_pos {t : ℝ} (ht : 0 ≤ t) : 0 < collapsePoly t := by
  unfold collapsePoly
  positivity

private theorem continuousOn_weight : ContinuousOn collapseWeight (Icc 0 1) := by
  refine ContinuousOn.div (by fun_prop) ?_ fun s hs => (sqrt_pos.2 (poly_pos (sq_mem hs).1)).ne'
  unfold collapsePoly
  fun_prop

private theorem continuousAt_weight {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ContinuousAt collapseWeight s := by
  refine ContinuousAt.div (by fun_prop) ?_ (sqrt_pos.2 (poly_pos (sq_mem hs).1)).ne'
  unfold collapsePoly
  fun_prop

private theorem weight_integrable {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable collapseWeight volume a b :=
  (continuousOn_weight.mono (uIcc_subset_Icc ha hb)).intervalIntegrable

private theorem sigma_mem (X : ℝ) : √(1 - √X) ∈ Icc (0 : ℝ) 1 :=
  ⟨sqrt_nonneg _, sqrt_le_one.2 (sub_le_self _ (sqrt_nonneg _))⟩

theorem collapseIntegral_one : collapseIntegral 1 = 0 := by
  simp [collapseIntegral]

theorem continuousOn_collapseIntegral : ContinuousOn collapseIntegral (Icc 0 1) := by
  have h : ContinuousOn (fun b => ∫ s in (0 : ℝ)..b, collapseWeight s) (Icc 0 1) := by
    have := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (f := collapseWeight) (a := 0) (b := 1)
      (by rw [uIcc_of_le zero_le_one]; exact continuousOn_weight.integrableOn_Icc)
    rwa [uIcc_of_le zero_le_one] at this
  exact h.comp (by fun_prop : Continuous fun X : ℝ => √(1 - √X)).continuousOn
    fun X _ => sigma_mem X

/-- The derivative: `-x^{3/2} (1 - x³)^{-1/2}`. -/
theorem hasDerivAt_collapseIntegral {X : ℝ} (hX : X ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt collapseIntegral (-(X * √X / √(1 - X ^ 3))) X := by
  have hr0 : 0 < √X := sqrt_pos.2 hX.1
  have hr1 : √X < 1 := (sqrt_lt' one_pos).2 (by simpa using hX.2)
  have hrr : √X ^ 2 = X := sq_sqrt hX.1.le
  set σ := √(1 - √X) with hσ
  have hσ0 : 0 < σ := sqrt_pos.2 (sub_pos.2 hr1)
  have hσσ : σ ^ 2 = 1 - √X := sq_sqrt (sub_pos.2 hr1).le
  have hσ1 : σ < 1 := (sqrt_lt' one_pos).2 (by simpa using hr0)
  have hmem : σ ∈ Icc (0 : ℝ) 1 := ⟨hσ0.le, hσ1.le⟩
  have hcont : ∀ᶠ s in nhds σ, ContinuousAt collapseWeight s := by
    filter_upwards [Ioo_mem_nhds hσ0 hσ1] with s hs
    exact continuousAt_weight (Ioo_subset_Icc_self hs)
  have hd : HasDerivAt (fun b => ∫ s in (0 : ℝ)..b, collapseWeight s) (collapseWeight σ) σ :=
    intervalIntegral.integral_hasDerivAt_right
      (weight_integrable (left_mem_Icc.2 zero_le_one) hmem)
      (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
        (fun s hs => continuousAt_weight (Ioo_subset_Icc_self hs)) σ ⟨hσ0, hσ1⟩)
      (continuousAt_weight hmem)
  have hdσ : HasDerivAt (fun X => √(1 - √X)) (-(1 / (2 * √X)) / (2 * σ)) X :=
    (((hasDerivAt_sqrt hX.1.ne').const_sub 1).sqrt (sub_pos.2 hr1).ne')
  refine (hd.comp X hdσ).congr_deriv ?_
  have hp := poly_pos (sqrt_nonneg X)
  have hroot : √(1 - X ^ 3) = σ * √(collapsePoly √X) := by
    rw [hσ, ← sqrt_mul (sub_pos.2 hr1).le]
    congr 1
    have h6 : √X ^ 6 = X ^ 3 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, hrr]
    rw [← h6, collapsePoly]
    ring
  have hsp : 0 < √(collapsePoly √X) := sqrt_pos.2 hp
  rw [collapseWeight, hσσ, sub_sub_cancel, hroot]
  have h4 : √X ^ 4 = X ^ 2 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, hrr]
  rw [h4]
  field_simp
  linear_combination (4 * X) * hrr

theorem strictAntiOn_collapseIntegral : StrictAntiOn collapseIntegral (Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuousOn_collapseIntegral fun X hX => ?_
  rw [interior_Icc] at hX
  rw [(hasDerivAt_collapseIntegral hX).deriv, neg_neg_iff_pos]
  have h1 : 0 < 1 - X ^ 3 := sub_pos.2 (pow_lt_one₀ hX.1.le hX.2 three_ne_zero)
  exact div_pos (mul_pos hX.1 (sqrt_pos.2 hX.1)) (sqrt_pos.2 h1)

/-- `collapseIntegral X` is `∫_X^1 x^{3/2} (1 - x³)^{-1/2} dx`, and the integrand is integrable
up to the singular end. -/
theorem collapseIntegral_eq_integral {X : ℝ} (hX : X ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun x => x * √x / √(1 - x ^ 3)) volume X 1 ∧
      ∫ x in X..1, x * √x / √(1 - x ^ 3) = collapseIntegral X := by
  have hsub : Icc X 1 ⊆ Icc 0 1 := Icc_subset_Icc_left hX.1
  have hc : ContinuousOn (fun x => -collapseIntegral x) (Icc X 1) :=
    (continuousOn_collapseIntegral.mono hsub).neg
  have hd : ∀ x ∈ Ioo X 1, HasDerivAt (fun x => -collapseIntegral x)
      (x * √x / √(1 - x ^ 3)) x := fun x hx => by
    have h := (hasDerivAt_collapseIntegral ⟨hX.1.trans_lt hx.1, hx.2⟩).neg
    rwa [neg_neg] at h
  have hi : IntervalIntegrable (fun x => x * √x / √(1 - x ^ 3)) volume X 1 := by
    refine (intervalIntegrable_iff_integrableOn_Ioc_of_le hX.2).2 ?_
    refine intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun x hx => ?_
    have h0 : 0 ≤ x := hX.1.trans hx.1.le
    positivity
  refine ⟨hi, ?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hX.2 hc hd hi, collapseIntegral_one]
  ring

/-! ### The number `collapseIntegral 0` -/

/-- The primitive of `4 s² (1 - s²)⁴`. -/
private noncomputable def primitive (s : ℝ) : ℝ :=
  4 * (s ^ 3 / 3 - 4 * s ^ 5 / 5 + 6 * s ^ 7 / 7 - 4 * s ^ 9 / 9 + s ^ 11 / 11)

private theorem weight_piece {a b lo hi : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hlo : 0 ≤ lo) (h1 : lo ^ 2 * collapsePoly (1 - a ^ 2) ≤ 1) (hhi : 0 ≤ hi)
    (h2 : 1 ≤ hi ^ 2 * collapsePoly (1 - b ^ 2)) :
    lo * (primitive b - primitive a) ≤ ∫ s in a..b, collapseWeight s * s ^ 2 ∧
      ∫ s in a..b, collapseWeight s * s ^ 2 ≤ hi * (primitive b - primitive a) := by
  have hsub : Icc a b ⊆ Icc 0 1 := Icc_subset_Icc ha hb
  set P : ℝ → ℝ := fun s => 4 * s ^ 2 * (1 - s ^ 2) ^ 4 with hP
  have hPc : Continuous P := by fun_prop
  have hPi : ∫ s in a..b, P s = primitive b - primitive a := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => ?_)
      (hPc.intervalIntegrable _ _)
    have h := ((((((hasDerivAt_pow 3 s).div_const 3).sub
      (((hasDerivAt_pow 5 s).const_mul 4).div_const 5)).add
      (((hasDerivAt_pow 7 s).const_mul 6).div_const 7)).sub
      (((hasDerivAt_pow 9 s).const_mul 4).div_const 9)).add
      ((hasDerivAt_pow 11 s).div_const 11)).const_mul 4
    refine h.congr_deriv ?_
    simp only [hP, Nat.cast_ofNat, Nat.add_one_sub_one]
    ring
  have hf : IntervalIntegrable (fun s => collapseWeight s * s ^ 2) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact (continuousOn_weight.mono hsub).mul (by fun_prop)
  have hmono : ∀ x y : ℝ, 0 ≤ y → y ≤ x → collapsePoly y ≤ collapsePoly x := fun x y hy hxy => by
    have hx : 0 ≤ x := hy.trans hxy
    unfold collapsePoly
    gcongr
  have key : ∀ s ∈ Icc a b, lo * P s ≤ collapseWeight s * s ^ 2 ∧
      collapseWeight s * s ^ 2 ≤ hi * P s := by
    intro s hs
    have hs01 := hsub hs
    have ht := (sq_mem hs01).1
    have hpos := poly_pos ht
    have hR : 0 < √(collapsePoly (1 - s ^ 2)) := sqrt_pos.2 hpos
    have e : collapseWeight s * s ^ 2 = P s / √(collapsePoly (1 - s ^ 2)) := by
      rw [collapseWeight, hP]
      ring
    have hP0 : 0 ≤ P s := by positivity
    have hsa : collapsePoly (1 - s ^ 2) ≤ collapsePoly (1 - a ^ 2) :=
      hmono _ _ ht (sub_le_sub_left (pow_le_pow_left₀ ha hs.1 2) 1)
    have hsb : collapsePoly (1 - b ^ 2) ≤ collapsePoly (1 - s ^ 2) :=
      hmono _ _ (sq_mem ⟨ha.trans hab, hb⟩).1
        (sub_le_sub_left (pow_le_pow_left₀ hs01.1 hs.2 2) 1)
    have hl : lo * √(collapsePoly (1 - s ^ 2)) ≤ 1 := by
      refine (sq_le_one_iff₀ (mul_nonneg hlo hR.le)).1 ?_
      rw [mul_pow, sq_sqrt hpos.le]
      exact (mul_le_mul_of_nonneg_left hsa (sq_nonneg _)).trans h1
    have hu : 1 ≤ hi * √(collapsePoly (1 - s ^ 2)) := by
      refine (one_le_sq_iff₀ (mul_nonneg hhi hR.le)).1 ?_
      rw [mul_pow, sq_sqrt hpos.le]
      exact h2.trans (mul_le_mul_of_nonneg_left hsb (sq_nonneg _))
    rw [e, le_div_iff₀ hR, div_le_iff₀ hR]
    constructor
    · calc lo * P s * √(collapsePoly (1 - s ^ 2))
          = (lo * √(collapsePoly (1 - s ^ 2))) * P s := by ring
        _ ≤ P s := mul_le_of_le_one_left hP0 hl
    · calc P s ≤ (hi * √(collapsePoly (1 - s ^ 2))) * P s := le_mul_of_one_le_left hP0 hu
        _ = hi * P s * √(collapsePoly (1 - s ^ 2)) := by ring
  rw [← hPi, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  exact ⟨intervalIntegral.integral_mono_on hab ((hPc.const_mul lo).intervalIntegrable _ _) hf
      fun s hs => (key s hs).1,
    intervalIntegral.integral_mono_on hab hf ((hPc.const_mul hi).intervalIntegrable _ _)
      fun s hs => (key s hs).2⟩

private theorem integral_weight_sq_bounds :
    (769 / 10000 : ℝ) < ∫ s in (0 : ℝ)..1, collapseWeight s * s ^ 2 ∧
      ∫ s in (0 : ℝ)..1, collapseWeight s * s ^ 2 < 844 / 10000 := by
  have hi : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      IntervalIntegrable (fun s => collapseWeight s * s ^ 2) volume a b := fun a b ha hb =>
    ((continuousOn_weight.mono (uIcc_subset_Icc ha hb)).mul (by fun_prop)).intervalIntegrable
  have h0 := weight_piece (a := 0) (b := (1 / 12)) (lo := (51 / 125)) (hi := (103 / 250))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h1 := weight_piece (a := (1 / 12)) (b := (1 / 6)) (lo := (411 / 1000)) (hi := (423 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h2 := weight_piece (a := (1 / 6)) (b := (1 / 4)) (lo := (211 / 500)) (hi := (221 / 500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h3 := weight_piece (a := (1 / 4)) (b := (1 / 3)) (lo := (441 / 1000)) (hi := (469 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h4 := weight_piece (a := (1 / 3)) (b := (5 / 12)) (lo := (117 / 250)) (hi := (101 / 200))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h5 := weight_piece (a := (5 / 12)) (b := (1 / 2)) (lo := (63 / 125)) (hi := (69 / 125))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h6 := weight_piece (a := (1 / 2)) (b := (7 / 12)) (lo := (551 / 1000)) (hi := (609 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h7 := weight_piece (a := (7 / 12)) (b := (2 / 3)) (lo := (76 / 125)) (hi := (677 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h8 := weight_piece (a := (2 / 3)) (b := (3 / 4)) (lo := (169 / 250)) (hi := (753 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h9 := weight_piece (a := (3 / 4)) (b := (5 / 6)) (lo := (94 / 125)) (hi := (417 / 500))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h10 := weight_piece (a := (5 / 6)) (b := (11 / 12)) (lo := (833 / 1000)) (hi := (917 / 1000))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have h11 := weight_piece (a := (11 / 12)) (b := 1) (lo := (229 / 250)) (hi := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num [collapsePoly])
    (by norm_num) (by norm_num [collapsePoly])
  have e1 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 / 12) (by norm_num) (by norm_num)) (hi (1 / 12) (1 / 6) (by norm_num) (by norm_num))
  have e2 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 / 6) (by norm_num) (by norm_num)) (hi (1 / 6) (1 / 4) (by norm_num) (by norm_num))
  have e3 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 / 4) (by norm_num) (by norm_num)) (hi (1 / 4) (1 / 3) (by norm_num) (by norm_num))
  have e4 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 / 3) (by norm_num) (by norm_num)) (hi (1 / 3) (5 / 12) (by norm_num) (by norm_num))
  have e5 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (5 / 12) (by norm_num) (by norm_num)) (hi (5 / 12) (1 / 2) (by norm_num) (by norm_num))
  have e6 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (1 / 2) (by norm_num) (by norm_num)) (hi (1 / 2) (7 / 12) (by norm_num) (by norm_num))
  have e7 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (7 / 12) (by norm_num) (by norm_num)) (hi (7 / 12) (2 / 3) (by norm_num) (by norm_num))
  have e8 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (2 / 3) (by norm_num) (by norm_num)) (hi (2 / 3) (3 / 4) (by norm_num) (by norm_num))
  have e9 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (3 / 4) (by norm_num) (by norm_num)) (hi (3 / 4) (5 / 6) (by norm_num) (by norm_num))
  have e10 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (5 / 6) (by norm_num) (by norm_num)) (hi (5 / 6) (11 / 12) (by norm_num) (by norm_num))
  have e11 := intervalIntegral.integral_add_adjacent_intervals
    (hi 0 (11 / 12) (by norm_num) (by norm_num)) (hi (11 / 12) 1 (by norm_num) (by norm_num))
  norm_num only [primitive] at *
  constructor <;> linarith [
     h0.1, h1.1, h2.1, h3.1, h4.1, h5.1, h6.1, h7.1, h8.1, h9.1, h10.1, h11.1, h0.2, h1.2, h2.2,
     h3.2, h4.2, h5.2, h6.2, h7.2, h8.2, h9.2, h10.2, h11.2, e1, e2, e3, e4, e5, e6, e7, e8, e9,
     e10, e11]

/-- `0.91 < √(3/2) ∫₀¹ x^{3/2} (1 - x³)^{-1/2} dx < 0.92`. -/
theorem collapseIntegral_zero_bounds :
    0.91 < √(3 / 2) * collapseIntegral 0 ∧ √(3 / 2) * collapseIntegral 0 < 0.92 := by
  have h0 : collapseIntegral 0 = ∫ s in (0 : ℝ)..1, collapseWeight s := by
    simp [collapseIntegral]
  -- the part `2/3 = ∫₀¹ x² (1 - x³)^{-1/2} dx`
  have h23 : ∫ s in (0 : ℝ)..1, collapseWeight s * (1 - s ^ 2) = 2 / 3 := by
    set H : ℝ → ℝ := fun s => 2 / 3 * √(1 - (1 - s ^ 2) ^ 6) with hH
    have hd : ∀ s ∈ Ioo (0 : ℝ) 1, HasDerivAt H (collapseWeight s * (1 - s ^ 2)) s := by
      intro s hs
      have hs01 := Ioo_subset_Icc_self hs
      have ht := (sq_mem hs01).1
      have hpos := poly_pos ht
      have hlt : (1 - s ^ 2) ^ 6 < 1 :=
        pow_lt_one₀ ht (sub_lt_self _ (pow_pos hs.1 2)) (by norm_num)
      have hroot : √(1 - (1 - s ^ 2) ^ 6) = s * √(collapsePoly (1 - s ^ 2)) := by
        have e : 1 - (1 - s ^ 2) ^ 6 = s ^ 2 * collapsePoly (1 - s ^ 2) := by
          unfold collapsePoly
          ring
        rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hs.1.le]
      have h := (((((hasDerivAt_pow 2 s).const_sub 1).fun_pow 6).const_sub 1).sqrt
        (sub_pos.2 hlt).ne').const_mul (2 / 3)
      refine h.congr_deriv ?_
      have hR : 0 < √(collapsePoly (1 - s ^ 2)) := sqrt_pos.2 hpos
      have hs0 := hs.1.ne'
      rw [hroot, collapseWeight]
      push_cast
      field_simp
      ring
    have hc : ContinuousOn H (Icc 0 1) := by fun_prop
    have hi : IntervalIntegrable (fun s => collapseWeight s * (1 - s ^ 2)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_weight.mul (by fun_prop)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hc hd hi]
    norm_num [hH]
  have hsplit : collapseIntegral 0 = 2 / 3 + ∫ s in (0 : ℝ)..1, collapseWeight s * s ^ 2 := by
    have h1 : IntervalIntegrable (fun s => collapseWeight s * (1 - s ^ 2)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_weight.mul (by fun_prop)
    have h2 : IntervalIntegrable (fun s => collapseWeight s * s ^ 2) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le zero_le_one]
      exact continuousOn_weight.mul (by fun_prop)
    rw [h0, ← h23, ← intervalIntegral.integral_add h1 h2]
    congr 1
    funext s
    ring
  have hJ := integral_weight_sq_bounds
  have hr : (12247 / 10000 : ℝ) < √(3 / 2) := by
    rw [lt_sqrt (by norm_num)]
    norm_num
  have hr' : √(3 / 2) < (12248 / 10000 : ℝ) := by
    rw [sqrt_lt' (by norm_num)]
    norm_num
  rw [hsplit]
  set J := ∫ s in (0 : ℝ)..1, collapseWeight s * s ^ 2
  constructor
  · calc (0.91 : ℝ) < 12247 / 10000 * (2 / 3 + 769 / 10000) := by norm_num
      _ ≤ √(3 / 2) * (2 / 3 + J) := by
        have := hJ.1
        exact mul_le_mul hr.le (by linarith) (by norm_num) (sqrt_nonneg _)
  · calc √(3 / 2) * (2 / 3 + J) ≤ 12248 / 10000 * (2 / 3 + 844 / 10000) := by
          have := hJ.1
          have := hJ.2
          exact mul_le_mul hr'.le (by linarith) (by linarith) (by norm_num)
      _ < 0.92 := by norm_num

end PhysicsMath.Mathematics
