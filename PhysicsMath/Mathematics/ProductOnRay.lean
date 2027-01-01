module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.SinSqDiv

/-!
# Numbers on a ray whose product has the modulus one

Let `λ = -κ + i ω` with `κ, ω > 0`, and let `X = arctan (κ/ω)`. The numbers `1 + x λ`, `x ≥ 0`, lie
on a ray that starts at `1`. For every `x ≥ 0`

  **`(sin² X / X) · arg (1 + x λ) + (1 - sin X cos X / X) · log |1 + x λ| ≤ κ x`**,

with equality for `x = 0` and for `1 + x λ = e^{2iX}`. So if the product of several such numbers has
the modulus `1`, then `(sin² X / X) ∑ arg (1 + x j λ) ≤ κ ∑ x j`, whatever their number is, with
equality if all of them are `1` or `e^{2iX}`. In the same way `∑ arg (1 + x j λ) ≤ 2 N X` for `N`
numbers. If the product of `N ≥ 3` such numbers with `x j > 0` is `1`, both inequalities together
give **`κ ∑ x j ≥ 2N sin² (π/N)`**, with equality if all `x j` are equal and the product turns once
around the origin. Pure mathematics; no physical assumption is used.

## Main definitions
- `decayAngle lam`: the angle `X = arctan (κ/ω)`

## Main results
- `arg_add_log_norm_le`: **the inequality for one number**
- `sum_arg_mul_le`: **the inequality for a product**
- `sum_arg_le`: the bound for the sum of the arguments
- `two_pi_le_sum_arg`: if the product is `1`, this sum is at least `2π`
- `re_neg_of_norm_prod_eq_one`: the sign of the real part follows from the modulus of the product
- `two_mul_card_mul_sin_sq_le`: **the bound without the angle**
-/

@[expose] public section

open Complex Finset Set

namespace PhysicsMath.Mathematics

/-- The angle `X = arctan (-Re λ / |Im λ|)`: it is close to `0` for an oscillation that decays
slowly, `π/4` if the decay rate and the frequency are equal, and close to `π/2` for a mode that
decays before it has turned. -/
noncomputable def decayAngle (lam : ℂ) : ℝ := Real.arctan (-lam.re / |lam.im|)

theorem decayAngle_conj (lam : ℂ) : decayAngle (starRingEnd ℂ lam) = decayAngle lam := by
  rw [decayAngle, decayAngle, conj_re, conj_im, abs_neg]

variable {lam : ℂ} (hre : lam.re < 0) (him : 0 < lam.im)

include hre him

theorem decayAngle_pos : 0 < decayAngle lam :=
  Real.arctan_pos.2 (div_pos (neg_pos.2 hre) (abs_pos.2 him.ne'))

omit hre him in
theorem decayAngle_lt : decayAngle lam < Real.pi / 2 := Real.arctan_lt_pi_div_two _

omit hre in
private theorem norm_pos : 0 < ‖lam‖ := norm_pos_iff.2 fun h => by simp [h] at him

omit hre in
private theorem sqrt_eq : √(1 + (-lam.re / |lam.im|) ^ 2) = ‖lam‖ / lam.im := by
  rw [abs_of_pos him, Real.sqrt_eq_iff_mul_self_eq_of_pos (div_pos (norm_pos him) him), ← sq,
    div_pow, ← normSq_eq_norm_sq, normSq_apply]
  field_simp
  ring

omit hre in
theorem sin_decayAngle : Real.sin (decayAngle lam) * ‖lam‖ = -lam.re := by
  have h2 := norm_pos him
  rw [decayAngle, Real.sin_arctan, sqrt_eq him, abs_of_pos him]
  field_simp

omit hre in
theorem cos_decayAngle : Real.cos (decayAngle lam) * ‖lam‖ = lam.im := by
  have h2 := norm_pos him
  rw [decayAngle, Real.cos_arctan, sqrt_eq him]
  field_simp

omit hre in
private theorem mem_slitPlane {x : ℝ} (hx : 0 ≤ x) : 1 + x * lam ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hx.eq_or_lt with h | h
  · left
    simp [← h]
  · right
    rw [add_im, one_im, zero_add, im_ofReal_mul]
    exact (mul_pos h him).ne'

omit hre in
/-- The derivative of `p x - q log |1 + x λ| - r arg (1 + x λ)`. -/
private theorem hasDerivAt_aux (p q r : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun x : ℝ => p * x - q * Real.log ‖1 + x * lam‖ - r * arg (1 + x * lam))
      (p - (q * (normSq lam * x + lam.re) + r * lam.im) / normSq (1 + x * lam)) x := by
  have h0 := mem_slitPlane him hx
  have h1 : HasDerivAt (fun x : ℝ => 1 + x * lam) lam x :=
    (((hasDerivAt_id x).ofReal_comp.mul_const lam).const_add 1).congr_deriv (by simp)
  have h2 := h1.clog_real h0
  have h3 := (reCLM.hasFDerivAt (x := log (1 + x * lam))).comp_hasDerivAt x h2
  have h4 := (imCLM.hasFDerivAt (x := log (1 + x * lam))).comp_hasDerivAt x h2
  simp only [Function.comp_def, reCLM_apply, imCLM_apply, log_re, log_im] at h3 h4
  refine ((((hasDerivAt_id x).const_mul p).sub (h3.const_mul q)).sub
    (h4.const_mul r)).congr_deriv ?_
  have h5 : normSq (1 + x * lam) ≠ 0 := (normSq_pos.2 (slitPlane_ne_zero h0)).ne'
  rw [div_re, div_im]
  simp only [add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul, zero_add]
  field_simp
  rw [normSq_apply lam]
  ring

omit hre in
/-- The number `1 + x λ` with the modulus `1`, for `x = 2κ/|λ|²`, is `e^{2iX}`. -/
private theorem one_add_eq_exp :
    1 + ((-2 * lam.re / normSq lam : ℝ) : ℂ) * lam = exp ((2 * decayAngle lam : ℝ) * I) := by
  have h1 := sin_decayAngle him
  have h2 := cos_decayAngle him
  have h3 := (norm_pos him).ne'
  have h4 := normSq_eq_norm_sq lam
  have h5 : normSq lam ≠ 0 := by
    rw [h4]
    positivity
  have h6 := Real.sin_sq_add_cos_sq (decayAngle lam)
  apply Complex.ext
  · rw [exp_ofReal_mul_I_re, Real.cos_two_mul', add_re, one_re, re_ofReal_mul]
    field_simp
    rw [h4]
    linear_combination (-‖lam‖ ^ 2) * h6 + 2 * (Real.sin (decayAngle lam) * ‖lam‖ - lam.re) * h1
  · rw [exp_ofReal_mul_I_im, Real.sin_two_mul, add_im, one_im, im_ofReal_mul, zero_add]
    field_simp
    rw [h4]
    linear_combination (-Real.sin (decayAngle lam) * ‖lam‖) * h2 - lam.im * h1

/-- The argument and the modulus of this number. -/
private theorem arg_exp : arg (1 + ((-2 * lam.re / normSq lam : ℝ) : ℂ) * lam)
    = 2 * decayAngle lam ∧ ‖1 + ((-2 * lam.re / normSq lam : ℝ) : ℂ) * lam‖ = 1 := by
  rw [one_add_eq_exp him, norm_exp_ofReal_mul_I, arg_exp_mul_I, toIocMod_eq_self]
  have := decayAngle_pos hre him
  have := decayAngle_lt (lam := lam)
  exact ⟨⟨by linarith [Real.pi_pos], by linarith⟩, rfl⟩

omit hre him in
/-- A function that increases up to `a`, decreases up to `b` and increases afterwards is not
negative if it is not negative at `0` and at `b`. -/
private theorem nonneg_of_deriv_sign_changes {F F' : ℝ → ℝ} {a b x : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hd : ∀ y, 0 ≤ y → HasDerivAt F (F' y) y) (h1 : ∀ y ∈ Ioo 0 a, 0 ≤ F' y)
    (h2 : ∀ y ∈ Ioo a b, F' y ≤ 0) (h3 : ∀ y ∈ Ioi b, 0 ≤ F' y) (h0 : 0 ≤ F 0) (hb : 0 ≤ F b)
    (hx : 0 ≤ x) : 0 ≤ F x := by
  have hc : ∀ s : Set ℝ, s ⊆ Ici 0 → ContinuousOn F s := fun s hs y hy =>
    (hd y (hs hy)).continuousAt.continuousWithinAt
  have hdiff : ∀ y, 0 ≤ y → ∀ s : Set ℝ, DifferentiableWithinAt ℝ F s y := fun y hy _ =>
    (hd y hy).differentiableAt.differentiableWithinAt
  rcases le_total x a with h | h
  · refine h0.trans (monotoneOn_of_deriv_nonneg (convex_Icc 0 a) (hc _ fun y hy => hy.1)
      (fun y hy => ?_) (fun y hy => ?_) ⟨le_rfl, ha⟩ ⟨hx, h⟩ hx)
    all_goals rw [interior_Icc] at hy
    · exact hdiff y hy.1.le _
    · rw [(hd y hy.1.le).deriv]
      exact h1 y hy
  rcases le_total x b with h' | h'
  · refine hb.trans (antitoneOn_of_deriv_nonpos (convex_Icc a b) (hc _ fun y hy => ha.trans hy.1)
      (fun y hy => ?_) (fun y hy => ?_) ⟨h, h'⟩ ⟨hab, le_rfl⟩ h')
    all_goals rw [interior_Icc] at hy
    · exact hdiff y (ha.trans hy.1.le) _
    · rw [(hd y (ha.trans hy.1.le)).deriv]
      exact h2 y hy
  · have hb0 := ha.trans hab
    refine hb.trans (monotoneOn_of_deriv_nonneg (convex_Ici b) (hc _ fun y hy => hb0.trans hy)
      (fun y hy => ?_) (fun y hy => ?_) self_mem_Ici h' h')
    all_goals rw [interior_Ici] at hy
    · exact hdiff y (hb0.trans (le_of_lt hy)) _
    · rw [(hd y (hb0.trans (le_of_lt hy))).deriv]
      exact h3 y hy

omit hre him in
/-- `(1 - 2 sin² X) X ≤ sin X cos X` for `0 < X < π/2`, that is, `θ cos θ ≤ sin θ` at `θ = 2X`. -/
private theorem one_sub_two_mul_sin_sq_mul_le {X : ℝ} (hX : 0 < X) (hX2 : X < Real.pi / 2) :
    (1 - 2 * Real.sin X ^ 2) * X ≤ Real.sin X * Real.cos X := by
  have hs : 0 < Real.sin X := Real.sin_pos_of_pos_of_lt_pi hX (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos X := Real.cos_pos_of_mem_Ioo ⟨by linarith, hX2⟩
  rcases le_or_gt (1 - 2 * Real.sin X ^ 2) 0 with h | h
  · exact (mul_nonpos_of_nonpos_of_nonneg h hX.le).trans (mul_pos hs hc).le
  have h7 : Real.cos (2 * X) = 1 - 2 * Real.sin X ^ 2 := by
    rw [Real.cos_two_mul']
    linarith [Real.sin_sq_add_cos_sq X]
  have h8 : 2 * X < Real.pi / 2 := by
    by_contra! h9
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h9 (by linarith)
    linarith
  have h9 := Real.lt_tan (by linarith : 0 < 2 * X) h8
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ (h7 ▸ h), h7, Real.sin_two_mul] at h9
  linarith

/-- **The inequality for one number on the ray**, with equality for `1` and `e^{2iX}`. -/
theorem arg_add_log_norm_le {x : ℝ} (hx : 0 ≤ x) :
    Real.sin (decayAngle lam) ^ 2 / decayAngle lam * arg (1 + x * lam)
      + (1 - Real.sin (decayAngle lam) * Real.cos (decayAngle lam) / decayAngle lam)
        * Real.log ‖1 + x * lam‖ ≤ -lam.re * x := by
  have hX := decayAngle_pos hre him
  have hX2 := decayAngle_lt (lam := lam)
  have h1 := sin_decayAngle him
  have h2 := cos_decayAngle him
  have harg := arg_exp hre him
  have hn := norm_pos him
  have hN := normSq_eq_norm_sq lam
  set X := decayAngle lam with hXdef
  set r := Real.sin X ^ 2 / X with hr
  set q := 1 - Real.sin X * Real.cos X / X with hq
  have hs : 0 < Real.sin X := Real.sin_pos_of_pos_of_lt_pi hX (by linarith [Real.pi_pos])
  have hc : 0 < Real.cos X := Real.cos_pos_of_mem_Ioo ⟨by linarith, hX2⟩
  have h6 := Real.sin_sq_add_cos_sq X
  -- the two zeros of the derivative
  have hq0 : 0 ≤ q := by
    rw [hq, sub_nonneg, div_le_one hX]
    exact (mul_le_of_le_one_right hs.le (Real.cos_le_one X)).trans (Real.sin_lt hX).le
  have hq2 : q ≤ 2 * Real.sin X ^ 2 := by
    rw [hq, sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ hX]
    exact one_sub_two_mul_sin_sq_mul_le hX hX2
  have hrq : r * lam.im = (1 - q) * -lam.re := by
    rw [← h1, ← h2, hr, hq]
    field_simp
    ring
  set F : ℝ → ℝ := fun x => -lam.re * x - q * Real.log ‖1 + x * lam‖ - r * arg (1 + x * lam)
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt F ((y - -2 * lam.re / normSq lam)
      * (normSq lam * (-lam.re * y - q)) / normSq (1 + y * lam)) y := fun y hy => by
    refine (hasDerivAt_aux him (-lam.re) q r hy).congr_deriv ?_
    have h7 := (normSq_pos.2 (slitPlane_ne_zero (mem_slitPlane him hy))).ne'
    have h8 : normSq lam ≠ 0 := by
      rw [hN]
      positivity
    field_simp
    have h9 : normSq (1 + y * lam) = 1 + 2 * y * lam.re + y ^ 2 * normSq lam := by
      rw [normSq_apply, normSq_apply]
      simp only [add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul, zero_add]
      ring
    rw [h9]
    linear_combination -hrq
  have hsq : -2 * lam.re / normSq lam = 2 * Real.sin X / ‖lam‖ := by
    rw [hN, neg_mul, ← mul_neg, ← h1]
    field_simp
  have hx1 : 0 ≤ q / -lam.re := div_nonneg hq0 (neg_pos.2 hre).le
  have hx12 : q / -lam.re ≤ -2 * lam.re / normSq lam := by
    rw [hsq, ← h1, div_le_div_iff₀ (mul_pos hs hn) hn]
    calc q * ‖lam‖ ≤ 2 * Real.sin X ^ 2 * ‖lam‖ := mul_le_mul_of_nonneg_right hq2 hn.le
      _ = _ := by ring
  have hpos : ∀ y : ℝ, 0 ≤ y → 0 < normSq (1 + y * lam) := fun y hy =>
    normSq_pos.2 (slitPlane_ne_zero (mem_slitPlane him hy))
  have hNn := normSq_nonneg lam
  have hκ : 0 < -lam.re := neg_pos.2 hre
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F (-2 * lam.re / normSq lam) = 0 := by
    simp only [F]
    rw [harg.1, harg.2, Real.log_one, hsq, ← h1, hr]
    field_simp
    ring
  have hcont : ∀ s : Set ℝ, s ⊆ Ici 0 → ContinuousOn F s := fun s hs y hy =>
    (hd y (hs hy)).continuousAt.continuousWithinAt
  have goal : 0 ≤ F x := by
    refine nonneg_of_deriv_sign_changes hx1 hx12 hd (fun y hy => ?_) (fun y hy => ?_)
      (fun y hy => ?_) hF0.ge hF1.ge hx
    · refine div_nonneg (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 (hy.2.le.trans hx12))
        (mul_nonpos_of_nonneg_of_nonpos hNn ?_)) (hpos y hy.1.le).le
      have := (le_div_iff₀' hκ).1 hy.2.le
      linarith
    · refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 hy.2.le) (mul_nonneg hNn ?_)) (hpos y (hx1.trans hy.1.le)).le
      have := (div_le_iff₀' hκ).1 hy.1.le
      linarith
    · have h0 := (hx1.trans hx12).trans (le_of_lt hy)
      refine div_nonneg (mul_nonneg (sub_nonneg.2 (le_of_lt hy)) (mul_nonneg hNn ?_))
        (hpos y h0).le
      have := (div_le_iff₀' hκ).1 (hx12.trans (le_of_lt hy))
      linarith
  simp only [F] at goal
  linarith

/-- The second inequality for one number on the ray, with equality for `e^{2iX}`. -/
theorem arg_sub_mul_tan_le {x : ℝ} (hx : 0 ≤ x) :
    (arg (1 + x * lam) - 2 * decayAngle lam) * Real.tan (decayAngle lam)
      ≤ Real.log ‖1 + x * lam‖ := by
  have harg := arg_exp hre him
  have htan : Real.tan (decayAngle lam) * lam.im = -lam.re := by
    rw [decayAngle, Real.tan_arctan, abs_of_pos him, div_mul_cancel₀ _ him.ne']
  have hN : 0 < normSq lam := normSq_pos.2 fun h => by simp [h] at him
  set F : ℝ → ℝ := fun x => 0 * x - (-1) * Real.log ‖1 + x * lam‖
    - Real.tan (decayAngle lam) * arg (1 + x * lam)
  have hpos : ∀ y : ℝ, 0 ≤ y → 0 < normSq (1 + y * lam) := fun y hy =>
    normSq_pos.2 (slitPlane_ne_zero (mem_slitPlane him hy))
  have hd : ∀ y : ℝ, 0 ≤ y →
      HasDerivAt F ((normSq lam * y - -2 * lam.re) / normSq (1 + y * lam)) y := fun y hy => by
    refine (hasDerivAt_aux him 0 (-1) (Real.tan (decayAngle lam)) hy).congr_deriv ?_
    rw [htan]
    ring
  have h0 : 0 ≤ -2 * lam.re / normSq lam := div_nonneg (by linarith) hN.le
  have hcont : ∀ s : Set ℝ, s ⊆ Ici 0 → ContinuousOn F s := fun s hs y hy =>
    (hd y (hs hy)).continuousAt.continuousWithinAt
  have goal : F (-2 * lam.re / normSq lam) ≤ F x := by
    rcases le_total x (-2 * lam.re / normSq lam) with h | h
    · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 (-2 * lam.re / normSq lam))
        (hcont _ fun y hy => hy.1) (fun y hy => ?_) (fun y hy => ?_) ⟨hx, h⟩ ⟨h0, le_rfl⟩ h
      all_goals rw [interior_Icc] at hy
      · exact (hd y hy.1.le).differentiableAt.differentiableWithinAt
      · rw [(hd y hy.1.le).deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 ((le_div_iff₀' hN).1 hy.2.le)) (hpos y hy.1.le).le
    · refine monotoneOn_of_deriv_nonneg (convex_Ici (-2 * lam.re / normSq lam))
        (hcont _ fun y hy => h0.trans hy) (fun y hy => ?_) (fun y hy => ?_) self_mem_Ici h h
      all_goals rw [interior_Ici] at hy
      · exact (hd y (h0.trans (le_of_lt hy))).differentiableAt.differentiableWithinAt
      · rw [(hd y (h0.trans (le_of_lt hy))).deriv]
        exact div_nonneg (sub_nonneg.2 ((div_le_iff₀' hN).1 (le_of_lt hy)))
          (hpos y (h0.trans (le_of_lt hy))).le
  simp only [F] at goal
  rw [harg.1, harg.2, Real.log_one] at goal
  linarith

variable {ι : Type*} [Fintype ι] {x : ι → ℝ}

omit hre in
private theorem sum_log_norm_eq (hx : ∀ j, 0 ≤ x j) (h : ‖∏ j, (1 + x j * lam)‖ = 1) :
    ∑ j, Real.log ‖1 + x j * lam‖ = 0 := by
  rw [← Real.log_prod fun j _ =>
    norm_ne_zero_iff.2 (slitPlane_ne_zero (mem_slitPlane him (hx j))), ← norm_prod, h,
    Real.log_one]

/-- **The inequality for a product** with the modulus `1`:
`(sin² X / X) ∑ arg (1 + x j λ) ≤ κ ∑ x j` for any number of factors. -/
theorem sum_arg_mul_le (hx : ∀ j, 0 ≤ x j) (h : ‖∏ j, (1 + x j * lam)‖ = 1) :
    Real.sin (decayAngle lam) ^ 2 / decayAngle lam * ∑ j, arg (1 + x j * lam)
      ≤ -lam.re * ∑ j, x j := by
  have h1 := sum_le_sum fun j (_ : j ∈ Finset.univ) => arg_add_log_norm_le hre him (hx j)
  rwa [sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_log_norm_eq him hx h, mul_zero,
    add_zero] at h1

/-- **The sum of the arguments** of `N` factors whose product has the modulus `1` is at most
`2 N X`. -/
theorem sum_arg_le (hx : ∀ j, 0 ≤ x j) (h : ‖∏ j, (1 + x j * lam)‖ = 1) :
    ∑ j, arg (1 + x j * lam) ≤ 2 * Fintype.card ι * decayAngle lam := by
  have h1 := sum_le_sum fun j (_ : j ∈ Finset.univ) => arg_sub_mul_tan_le hre him (hx j)
  rw [sum_log_norm_eq him hx h, ← sum_mul, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul] at h1
  have h2 := nonpos_of_mul_nonpos_left h1
    (Real.tan_pos_of_pos_of_lt_pi_div_two (decayAngle_pos hre him) decayAngle_lt)
  linarith

omit hre in
/-- If the product of the numbers is `1`, the sum of their arguments is a multiple of `2π`, and it
is not zero. -/
theorem two_pi_le_sum_arg (hx : ∀ j, 0 ≤ x j) (h : ∏ j, (1 + x j * lam) = 1) (hne : ∃ j, x j ≠ 0) :
    2 * Real.pi ≤ ∑ j, arg (1 + x j * lam) := by
  have h0 : ∀ j, 0 ≤ arg (1 + x j * lam) := fun j => arg_nonneg_iff.2 (by
    rw [add_im, one_im, zero_add, im_ofReal_mul]
    exact mul_nonneg (hx j) him.le)
  obtain ⟨k, hk⟩ := hne
  have h1 : 0 < ∑ j, arg (1 + x j * lam) := by
    refine sum_pos' (fun j _ => h0 j) ⟨k, mem_univ k, lt_of_le_of_ne (h0 k) fun h2 => ?_⟩
    have h3 := (arg_eq_zero_iff.1 h2.symm).2
    rw [add_im, one_im, zero_add, im_ofReal_mul] at h3
    exact (mul_ne_zero hk him.ne') h3
  have h2 : exp (((∑ j, arg (1 + x j * lam) : ℝ) : ℂ) * I) = 1 := by
    have h3 : ∏ j, (1 + x j * lam) = (‖∏ j, (1 + x j * lam)‖ : ℂ)
        * exp (((∑ j, arg (1 + x j * lam) : ℝ) : ℂ) * I) := by
      rw [ofReal_sum, sum_mul, exp_sum, norm_prod, ofReal_prod, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => (norm_mul_exp_arg_mul_I _).symm
    rw [h, norm_one, ofReal_one, one_mul] at h3
    exact h3.symm
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h2
  have h3 : ∑ j, arg (1 + x j * lam) = n * (2 * Real.pi) := by
    have h4 : ((∑ j, arg (1 + x j * lam) : ℝ) : ℂ) * I = ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by
      rw [hn]
      push_cast
      ring
    exact ofReal_injective (mul_right_cancel₀ I_ne_zero h4)
  rw [h3] at h1 ⊢
  have h5 : (0 : ℝ) < n := pos_of_mul_pos_left h1 Real.two_pi_pos.le
  have h6 : (1 : ℝ) ≤ n := by exact_mod_cast Int.cast_pos.1 h5
  exact le_mul_of_one_le_left Real.two_pi_pos.le h6

omit hre in
/-- If the product of numbers `1 + x j λ` with `x j > 0` has the modulus `1`, the real part of `λ`
is negative. -/
theorem re_neg_of_norm_prod_eq_one [Nonempty ι] (hx : ∀ j, 0 < x j)
    (h : ‖∏ j, (1 + x j * lam)‖ = 1) : lam.re < 0 := by
  by_contra! h0
  have h1 : ∀ j, 1 < normSq (1 + x j * lam) := fun j => by
    have h2 : normSq (1 + x j * lam) = 1 + 2 * (x j * lam.re) + (x j * lam.re) ^ 2
        + (x j * lam.im) ^ 2 := by
      rw [normSq_apply, add_re, one_re, re_ofReal_mul, add_im, one_im, im_ofReal_mul]
      ring
    have h3 := mul_nonneg (hx j).le h0
    have h4 := pow_pos (mul_pos (hx j) him) 2
    rw [h2]
    linarith [sq_nonneg (x j * lam.re)]
  have h2 := prod_lt_prod₀ (s := Finset.univ) (fun j _ => one_pos) (fun j _ => (h1 j).le)
    ⟨Classical.arbitrary ι, Finset.mem_univ _, h1 _⟩
  rw [prod_const_one, ← map_prod, normSq_eq_norm_sq, h, one_pow] at h2
  exact h2.false

omit hre in
/-- Three numbers on the ray with the product `1`. -/
private theorem nine_le_of_three {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j)
    (h : ∏ j, (1 + x j * lam) = 1) : 9 / 2 ≤ -lam.re * ∑ j, x j := by
  rw [Fin.prod_univ_three] at h
  have h0 : lam ≠ 0 := norm_pos_iff.1 (norm_pos him)
  have h1 : ((x 0 + x 1 + x 2 : ℝ) : ℂ) + (x 0 * x 1 + x 1 * x 2 + x 2 * x 0 : ℝ) * lam
      + (x 0 * x 1 * x 2 : ℝ) * (lam * lam) = 0 := by
    refine mul_left_cancel₀ h0 ?_
    push_cast
    linear_combination h
  have h2 := congrArg im h1
  rw [add_im, add_im, ofReal_im, im_ofReal_mul, im_ofReal_mul, mul_im, zero_im, zero_add] at h2
  have h3 : x 0 * x 1 + x 1 * x 2 + x 2 * x 0 = -lam.re * (2 * (x 0 * x 1 * x 2)) := by
    refine mul_right_cancel₀ him.ne' ?_
    linear_combination h2
  have p0 := hx 0
  have p1 := hx 1
  have p2 := hx 2
  have h4 : 0 < 2 * (x 0 * x 1 * x 2) := by positivity
  rw [Fin.sum_univ_three, eq_div_of_mul_eq h4.ne' h3.symm, div_mul_eq_mul_div, le_div_iff₀ h4]
  have h5 := mul_nonneg p0.le (sq_nonneg (x 1 - x 2))
  have h6 := mul_nonneg p1.le (sq_nonneg (x 2 - x 0))
  have h7 := mul_nonneg p2.le (sq_nonneg (x 0 - x 1))
  linarith

omit hre in
/-- **The bound without the angle**: if the product of `N ≥ 3` numbers `1 + x j λ` with `x j > 0` is
`1`, then `2N sin² (π/N) ≤ κ ∑ x j`. -/
theorem two_mul_card_mul_sin_sq_le (hN : 3 ≤ Fintype.card ι) (hx : ∀ j, 0 < x j)
    (h : ∏ j, (1 + x j * lam) = 1) :
    2 * Fintype.card ι * Real.sin (Real.pi / Fintype.card ι) ^ 2 ≤ -lam.re * ∑ j, x j := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hre := re_neg_of_norm_prod_eq_one him hx (by rw [h, norm_one])
  rcases hN.eq_or_lt with h3 | h4
  · have e := (Fintype.equivFinOfCardEq h3.symm).symm
    have h1 := nine_le_of_three him (x := fun j => x (e j)) (fun j => hx _)
      (by rw [e.prod_comp fun j => 1 + (x j : ℂ) * lam, h])
    rw [e.sum_comp x] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [← h3, Nat.cast_ofNat, Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hN4 : (4 : ℝ) ≤ Fintype.card ι := by exact_mod_cast h4
  have hN0 : (0 : ℝ) < Fintype.card ι := by linarith
  have hπ := Real.pi_pos
  have hX := decayAngle_pos hre him
  have h1 := two_pi_le_sum_arg him (fun j => (hx j).le) h
    ⟨Classical.arbitrary ι, (hx _).ne'⟩
  have h2 := sum_arg_le hre him (fun j => (hx j).le) (by rw [h, norm_one])
  have h5 := sum_arg_mul_le hre him (fun j => (hx j).le) (by rw [h, norm_one])
  have h6 : Real.pi / Fintype.card ι ≤ decayAngle lam := by
    rw [div_le_iff₀ hN0]
    linarith
  have h7 : Real.pi / Fintype.card ι ≤ Real.pi / 4 := div_le_div_of_nonneg_left hπ.le four_pos hN4
  have h8 := min_le_sin_sq_div (by positivity) h6 decayAngle_lt.le
  rw [min_eq_right (sin_sq_div_le (by positivity) h7)] at h8
  refine le_trans ?_ h5
  calc 2 * Fintype.card ι * Real.sin (Real.pi / Fintype.card ι) ^ 2
      = Real.sin (Real.pi / Fintype.card ι) ^ 2 / (Real.pi / Fintype.card ι) * (2 * Real.pi) := by
        field_simp
    _ ≤ _ := mul_le_mul h8 h1 (by positivity) (by positivity)

end PhysicsMath.Mathematics
