module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import PhysicsMath.Mathematics.Tanhc

/-!
# The minimum of `2k sin² (π/k) coth (A/2k)` is at an end of the interval

For `A > 0` the function `φ k = 2k sin² (π/k) coth (A/2k)` of a real number `k ≥ 3` has no minimum
inside of an interval: `φ k ≥ min (φ 3) (φ n)` for `3 ≤ k ≤ n`. In the limit `n → ∞` this is
`φ k ≥ min (φ 3) (4π²/A)`. In the variable `t = π/k` the derivative of `log φ` is `t` times the
function `(2 t cot t - 1)/t² - b/(t sinh (b t))`, `b = A/π`, which decreases: so `φ` increases first
and decreases then. Pure mathematics; no physical assumption is used.

## Main results
- `min_le_of_deriv_sign`: a function whose derivative changes its sign at most once, from `+` to
  `-`, has its minimum at an end of the interval
- `antitoneOn_mul_cot_sub_one_div_sq`, `antitoneOn_one_sub_div_sinh_div_sq`
- `min_le_mul_sin_sq_div_tanh`: **the minimum on `[3, n]` is at `3` or at `n`**
- `min_le_mul_sin_sq_div_tanh_of_three_le`: **the minimum on `[3, ∞)` is at `3` or at infinity**
- `four_mul_pi_sq_mul_tanh_le`: for `A ≥ 15/2` it is at infinity
-/

@[expose] public section

open Filter Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

/-- A function with the derivative `w D`, where `w ≥ 0` and `D` decreases, is at least as large as
at one of the two ends of the interval. -/
theorem min_le_of_deriv_sign {F w D : ℝ → ℝ} {a b x : ℝ}
    (hF : ∀ t ∈ Icc a b, HasDerivAt F (w t * D t) t) (hw : ∀ t ∈ Icc a b, 0 ≤ w t)
    (hD : AntitoneOn D (Icc a b)) (hx : x ∈ Icc a b) : min (F a) (F b) ≤ F x := by
  rcases le_total 0 (D x) with h | h
  · have hs : Icc a x ⊆ Icc a b := Icc_subset_Icc_right hx.2
    refine (min_le_left _ _).trans (monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a x)
      (fun t ht => (hF t (hs ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (hs (interior_subset ht))).hasDerivWithinAt) (fun t ht => ?_)
      (left_mem_Icc.2 hx.1) (right_mem_Icc.2 hx.1) hx.1)
    have ht := interior_subset ht
    exact mul_nonneg (hw t (hs ht)) (h.trans (hD (hs ht) hx ht.2))
  · have hs : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
    refine (min_le_right _ _).trans (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc x b)
      (fun t ht => (hF t (hs ht)).continuousAt.continuousWithinAt)
      (fun t ht => (hF t (hs (interior_subset ht))).hasDerivWithinAt) (fun t ht => ?_)
      (left_mem_Icc.2 hx.2) (right_mem_Icc.2 hx.2) hx.2)
    have ht := interior_subset ht
    exact mul_nonpos_of_nonneg_of_nonpos (hw t (hs ht)) ((hD hx (hs ht) ht.1).trans h)

/-- A function on `[0, c)` with the value zero and a nonnegative derivative is nonnegative. -/
private theorem nonneg_of_deriv_nonneg {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) {x : ℝ} (hx : 0 ≤ x) (h : ∀ t ∈ Icc 0 x, 0 ≤ f' t) :
    0 ≤ f x := by
  rw [← h0]
  exact monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun t _ => (hf t).continuousAt.continuousWithinAt) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t ht => h t (interior_subset ht)) (left_mem_Icc.2 hx) (right_mem_Icc.2 hx) hx

/-- `2 sin² t ≤ t² + t sin t cos t`. -/
private theorem two_mul_sin_sq_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t < π / 2) :
    2 * sin t ^ 2 ≤ t ^ 2 + t * (sin t * cos t) := by
  have hs := fun x => hasDerivAt_sin x
  have hc := fun x => hasDerivAt_cos x
  have h2 : ∀ x ∈ Icc 0 t, 0 ≤ 2 * x - 3 * (sin x * cos x) + x * (cos x ^ 2 - sin x ^ 2) :=
    fun x hx => nonneg_of_deriv_nonneg
      (f := fun x => 2 * x - 3 * (sin x * cos x) + x * (cos x ^ 2 - sin x ^ 2))
      (f' := fun x => 4 * (sin x * (sin x - x * cos x))) (by simp)
      (fun x => ((((hasDerivAt_id x).const_mul 2).sub (((hs x).mul (hc x)).const_mul 3)).add
        ((hasDerivAt_id x).mul (((hc x).pow 2).sub ((hs x).pow 2)))).congr_deriv (by
          simp only [id, Nat.cast_ofNat, Pi.sub_apply, Pi.pow_apply]
          linear_combination (-2) * sin_sq_add_cos_sq x)) hx.1 fun y hy => by
      have hy1 : y < π / 2 := (hy.2.trans hx.2).trans_lt h1
      have h3 : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, hy.1], hy1⟩
      have h4 := le_tan hy.1 hy1
      rw [tan_eq_sin_div_cos, le_div_iff₀ h3] at h4
      have h5 := sin_nonneg_of_nonneg_of_le_pi hy.1 (by linarith [pi_pos])
      exact mul_nonneg zero_le_four (mul_nonneg h5 (sub_nonneg.2 h4))
  have h3 := nonneg_of_deriv_nonneg (f := fun x => x ^ 2 + x * (sin x * cos x) - 2 * sin x ^ 2)
    (by simp) (fun x => ((((hasDerivAt_id x).pow 2).add
      ((hasDerivAt_id x).mul ((hs x).mul (hc x)))).sub (((hs x).pow 2).const_mul 2)).congr_deriv
        (by
          simp only [id, Nat.cast_ofNat, Pi.mul_apply]
          ring : _ = 2 * x - 3 * (sin x * cos x) + x * (cos x ^ 2 - sin x ^ 2))) h0 h2
  linarith

/-- `(t cot t - 1)/t²` decreases on `(0, π/2)`. -/
theorem antitoneOn_mul_cot_sub_one_div_sq :
    AntitoneOn (fun t => (t * (cos t / sin t) - 1) / t ^ 2) (Ioo 0 (π / 2)) := by
  have hd : ∀ t ∈ Ioo 0 (π / 2), HasDerivAt (fun t => (t * (cos t / sin t) - 1) / t ^ 2)
      ((2 * sin t ^ 2 - (t ^ 2 + t * (sin t * cos t))) / (t ^ 3 * sin t ^ 2)) t := fun t ht => by
    have hs : sin t ≠ 0 := (sin_pos_of_pos_of_lt_pi ht.1 (by linarith [pi_pos, ht.2])).ne'
    have ht0 := ht.1.ne'
    refine ((((hasDerivAt_id t).mul ((hasDerivAt_cos t).div (hasDerivAt_sin t) hs)).sub_const
      1).div ((hasDerivAt_id t).pow 2) (pow_ne_zero 2 ht0)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    field_simp
    linear_combination (-t ^ 3) * sin_sq_add_cos_sq t
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht := interior_subset ht
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (two_mul_sin_sq_le ht.1.le ht.2))
    (mul_nonneg (pow_pos ht.1 3).le (sq_nonneg _))

/-- `y sinh y + y² cosh y ≤ 2 sinh² y` for `y ≥ 0`. -/
private theorem mul_sinh_add_le {y : ℝ} (h0 : 0 ≤ y) :
    y * sinh y + y ^ 2 * cosh y ≤ 2 * sinh y ^ 2 := by
  have hs := fun x => hasDerivAt_sinh x
  have hc := fun x => hasDerivAt_cosh x
  have h1 : ∀ x, 0 ≤ x → 0 ≤ cosh x - 1 - x ^ 2 / 2 := fun x hx =>
    nonneg_of_deriv_nonneg (f := fun x => cosh x - 1 - x ^ 2 / 2) (f' := fun x => sinh x - x)
      (by simp) (fun x => (((hc x).sub_const 1).sub
        (((hasDerivAt_id x).pow 2).div_const 2)).congr_deriv (by simp [id])) hx
      fun t ht => sub_nonneg.2 (self_le_sinh_iff.2 ht.1)
  have h2 : ∀ x, 0 ≤ x → 0 ≤ 4 * (sinh x * cosh x) - sinh x - 3 * (x * cosh x) - x ^ 2 * sinh x :=
    fun x hx => nonneg_of_deriv_nonneg
      (f := fun x => 4 * (sinh x * cosh x) - sinh x - 3 * (x * cosh x) - x ^ 2 * sinh x)
      (f' := fun x => 4 * (cosh x ^ 2 + sinh x ^ 2) - 4 * cosh x - 5 * (x * sinh x)
        - x ^ 2 * cosh x) (by simp)
      (fun x => (((((hs x).mul (hc x)).const_mul 4).sub (hs x)).sub
        (((hasDerivAt_id x).mul (hc x)).const_mul 3)).sub
          (((hasDerivAt_id x).pow 2).mul (hs x)) |>.congr_deriv (by
            simp only [id, Nat.cast_ofNat, Pi.pow_apply]
            ring)) hx fun t ht => by
      have h3 := self_le_sinh_iff.2 ht.1
      have h4 := h1 t ht.1
      have h5 := cosh_sq t
      have h6 : t * sinh t ≤ sinh t * sinh t :=
        mul_le_mul_of_nonneg_right h3 (ht.1.trans h3)
      have h7 : t ^ 2 * cosh t ≤ 2 * (cosh t - 1) * cosh t :=
        mul_le_mul_of_nonneg_right (by linarith) (cosh_pos t).le
      nlinarith [sq_nonneg (cosh t - 1)]
  have h3 := nonneg_of_deriv_nonneg
    (f := fun x => 2 * sinh x ^ 2 - x * sinh x - x ^ 2 * cosh x) (by simp)
    (fun x => ((((hs x).pow 2).const_mul 2).sub ((hasDerivAt_id x).mul (hs x))).sub
      (((hasDerivAt_id x).pow 2).mul (hc x)) |>.congr_deriv (by
        simp only [id, Nat.cast_ofNat, Pi.pow_apply]
        ring : _ = 4 * (sinh x * cosh x) - sinh x - 3 * (x * cosh x) - x ^ 2 * sinh x)) h0
    fun t ht => h2 t ht.1
  linarith

/-- `(1 - y/sinh y)/y²` decreases on `(0, ∞)`. -/
theorem antitoneOn_one_sub_div_sinh_div_sq :
    AntitoneOn (fun y => (1 - y / sinh y) / y ^ 2) (Ioi 0) := by
  have hd : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt (fun y => (1 - y / sinh y) / y ^ 2)
      ((y * sinh y + y ^ 2 * cosh y - 2 * sinh y ^ 2) / (y ^ 3 * sinh y ^ 2)) y := fun y hy => by
    have hs : sinh y ≠ 0 := (sinh_pos_iff.2 hy).ne'
    have hy0 : y ≠ 0 := (mem_Ioi.1 hy).ne'
    refine ((((hasDerivAt_id y).div (hasDerivAt_sinh y) hs).const_sub 1).div
      ((hasDerivAt_id y).pow 2) (pow_ne_zero 2 hy0)).congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.div_apply, Pi.pow_apply]
    field_simp
    ring
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) fun t ht => ?_
  have ht := mem_Ioi.1 (interior_subset ht)
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (mul_sinh_add_le ht.le))
    (mul_nonneg (pow_pos ht 3).le (sq_nonneg _))

private theorem tanh_pos {x : ℝ} (hx : 0 < x) : 0 < tanh x := by
  rw [tanh_eq_sinh_div_cosh]
  exact div_pos (sinh_pos_iff.2 hx) (cosh_pos x)

/-- In the variable `t = π/k`. -/
private theorem min_le_sin_sq_div_mul_tanh {b t₁ t₂ t : ℝ} (hb : 0 < b) (h1 : 0 < t₁)
    (h2 : t₂ < π / 2) (ht : t ∈ Icc t₁ t₂) :
    min (sin t₁ ^ 2 / (t₁ * tanh (b * t₁))) (sin t₂ ^ 2 / (t₂ * tanh (b * t₂)))
      ≤ sin t ^ 2 / (t * tanh (b * t)) := by
  have hI : ∀ s ∈ Icc t₁ t₂, s ∈ Ioo 0 (π / 2) := fun s hs =>
    ⟨h1.trans_le hs.1, hs.2.trans_lt h2⟩
  have hT : ∀ s ∈ Icc t₁ t₂, 0 < tanh (b * s) := fun s hs =>
    tanh_pos (mul_pos hb (hI s hs).1)
  refine min_le_of_deriv_sign (F := fun t => sin t ^ 2 / (t * tanh (b * t)))
    (w := fun t => sin t ^ 2 / (t * tanh (b * t)) * t)
    (D := fun t => 2 * ((t * (cos t / sin t) - 1) / t ^ 2)
      + (2 * b) ^ 2 * ((1 - 2 * b * t / sinh (2 * b * t)) / (2 * b * t) ^ 2))
    (fun s hs => ?_) (fun s hs => ?_) ?_ ht
  · have hs0 := (hI s hs).1
    have h3 : sin s ≠ 0 := (sin_pos_of_pos_of_lt_pi hs0 (by linarith [pi_pos, (hI s hs).2])).ne'
    have h4 : sinh (b * s) ≠ 0 := (sinh_pos_iff.2 (mul_pos hb hs0)).ne'
    have h5 := (cosh_pos (b * s)).ne'
    have h6 : sinh (2 * b * s) = 2 * sinh (b * s) * cosh (b * s) := by
      rw [← sinh_two_mul, mul_assoc]
    have h7 : HasDerivAt (fun t => tanh (b * t)) (1 / cosh (b * s) ^ 2 * (b * 1)) s :=
      (hasDerivAt_tanh (b * s)).comp s ((hasDerivAt_id s).const_mul b)
    refine (((hasDerivAt_sin s).pow 2).div ((hasDerivAt_id s).mul h7)
      (mul_pos hs0 (hT s hs)).ne').congr_deriv ?_
    simp only [id, Nat.cast_ofNat, Pi.mul_apply, Pi.pow_apply, h6, tanh_eq_sinh_div_cosh]
    have := hs0.ne'
    have := hb.ne'
    field_simp
    ring
  · have := hT s hs
    have := (hI s hs).1
    positivity
  · refine fun s hs r hr hsr => add_le_add (mul_le_mul_of_nonneg_left
      (antitoneOn_mul_cot_sub_one_div_sq (hI s hs) (hI r hr) hsr) two_pos.le)
      (mul_le_mul_of_nonneg_left (antitoneOn_one_sub_div_sinh_div_sq ?_ ?_ ?_) (sq_nonneg _))
    · exact mul_pos (mul_pos two_pos hb) (hI s hs).1
    · exact mul_pos (mul_pos two_pos hb) (hI r hr).1
    · exact mul_le_mul_of_nonneg_left hsr (mul_pos two_pos hb).le

/-- **The minimum of `2k sin² (π/k) coth (A/2k)` on `[3, n]` is at `3` or at `n`.** -/
theorem min_le_mul_sin_sq_div_tanh {A k n : ℝ} (hA : 0 < A) (h3 : 3 ≤ k) (hn : k ≤ n) :
    min (2 * 3 * sin (π / 3) ^ 2 / tanh (A / (2 * 3)))
      (2 * n * sin (π / n) ^ 2 / tanh (A / (2 * n)))
        ≤ 2 * k * sin (π / k) ^ 2 / tanh (A / (2 * k)) := by
  have hk : 0 < k := by linarith
  have e : ∀ x : ℝ, 0 < x → 2 * x * sin (π / x) ^ 2 / tanh (A / (2 * x))
      = 2 * π * (sin (π / x) ^ 2 / (π / x * tanh (A / (2 * π) * (π / x)))) := fun x hx => by
    have h1 : A / (2 * π) * (π / x) = A / (2 * x) := by field_simp
    have := (tanh_pos (div_pos hA (mul_pos two_pos hx))).ne'
    rw [h1]
    field_simp
  rw [e 3 three_pos, e n (hk.trans_le hn), e k hk, ← mul_min_of_nonneg _ _ two_pi_pos.le, min_comm]
  refine mul_le_mul_of_nonneg_left (min_le_sin_sq_div_mul_tanh (div_pos hA two_pi_pos)
    (div_pos pi_pos (hk.trans_le hn)) (div_lt_div_of_pos_left pi_pos two_pos (by norm_num))
    ⟨div_le_div_of_nonneg_left pi_pos.le hk hn, div_le_div_of_nonneg_left pi_pos.le three_pos h3⟩)
    two_pi_pos.le

/-- `2n sin² (π/n) coth (A/2n) → 4π²/A`. -/
theorem tendsto_mul_sin_sq_div_tanh {A : ℝ} (hA : A ≠ 0) :
    Tendsto (fun n : ℝ => 2 * n * sin (π / n) ^ 2 / tanh (A / (2 * n))) atTop
      (𝓝 (4 * π ^ 2 / A)) := by
  have h1 := (((hasDerivAt_id (0 : ℝ)).const_mul π).sin).tendsto_slope_zero
  have h2 := ((hasDerivAt_tanh (A / 2 * 0)).comp (0 : ℝ)
    ((hasDerivAt_id (0 : ℝ)).const_mul (A / 2))).tendsto_slope_zero
  have h3 := (((h1.pow 2).const_mul 2).div h2 (by simpa using hA)).comp
    (tendsto_inv_atTop_nhdsGT_zero.mono_right (nhdsWithin_mono 0 fun x hx => ne_of_gt hx))
  have e : 2 * (cos (π * id 0) * (π * 1)) ^ 2 / (1 / cosh (A / 2 * 0) ^ 2 * (A / 2 * 1))
      = 4 * π ^ 2 / A := by
    simp only [id, mul_zero, cos_zero, cosh_zero]
    field_simp
    norm_num
  rw [e] at h3
  refine h3.congr' ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have h4 : A / 2 * n⁻¹ = A / (2 * n) := by field_simp
  simp only [Function.comp_apply, Pi.div_apply, id, zero_add, mul_zero, sin_zero,
    tanh_zero, sub_zero, smul_eq_mul, inv_inv, h4, ← div_eq_mul_inv]
  field_simp

/-- **The minimum of `2k sin² (π/k) coth (A/2k)` on `[3, ∞)` is at `3` or at infinity**, where the
function has the limit `4π²/A`. -/
theorem min_le_mul_sin_sq_div_tanh_of_three_le {A k : ℝ} (hA : 0 < A) (h3 : 3 ≤ k) :
    min (2 * 3 * sin (π / 3) ^ 2 / tanh (A / (2 * 3))) (4 * π ^ 2 / A)
      ≤ 2 * k * sin (π / k) ^ 2 / tanh (A / (2 * k)) :=
  le_of_tendsto (tendsto_const_nhds.min (tendsto_mul_sin_sq_div_tanh hA.ne'))
    ((eventually_ge_atTop k).mono fun _ hn => min_le_mul_sin_sq_div_tanh hA h3 hn)

/-- The value at `k = 3` is `9/2 coth (A/6)`. -/
theorem mul_sin_sq_div_tanh_three (A : ℝ) :
    2 * 3 * sin (π / 3) ^ 2 / tanh (A / (2 * 3)) = 9 / 2 / tanh (A / 6) := by
  rw [sin_pi_div_three, div_pow, sq_sqrt (by norm_num)]
  norm_num

/-- The value `4π²/A` at infinity is smaller than the value `9/2 coth (A/6)` at `k = 3` if
`x = A/6 ≥ 5/4`. -/
theorem four_mul_pi_sq_mul_tanh_le {x : ℝ} (hx : 5 / 4 ≤ x) : 4 * π ^ 2 * tanh x ≤ 27 * x := by
  have h0 : (0 : ℝ) < 5 / 4 := by norm_num
  have h1 : tanhc x ≤ tanhc (5 / 4) :=
    (strictAntiOn_of_deriv_neg (convex_Ioi 0) continuous_tanhc.continuousOn fun y hy =>
      deriv_tanhc_neg (interior_subset hy)).antitoneOn (mem_Ioi.2 h0) (h0.trans_le hx) hx
  have h2 : tanh (5 / 4) ≤ 0.8546 := by
    have h3 : exp (5 / 4) ^ 4 ≤ 3.56 ^ 4 := by
      have h4 : exp (5 / 4) ^ 4 = exp 1 ^ 5 := by
        rw [← exp_natCast_mul, ← exp_natCast_mul]
        norm_num
      rw [h4]
      exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 5).trans (by norm_num)
    have h5 : exp (5 / 4) ≤ 3.56 := (pow_le_pow_iff_left₀ (exp_pos _).le (by norm_num)
      four_ne_zero).1 h3
    have h6 := exp_pos (5 / 4)
    rw [tanh_eq, exp_neg, div_le_iff₀ (by positivity)]
    have h7 : exp (5 / 4) * (exp (5 / 4))⁻¹ = 1 := mul_inv_cancel₀ h6.ne'
    have h8 : (3.56 : ℝ)⁻¹ ≤ (exp (5 / 4))⁻¹ := inv_anti₀ h6 h5
    norm_num at h8 ⊢
    linarith
  have h3 : π ^ 2 ≤ 3.1416 ^ 2 := pow_le_pow_left₀ pi_pos.le pi_lt_d4.le 2
  rw [← mul_tanhc x]
  rw [tanhc_of_ne_zero h0.ne'] at h1
  have h4 : 4 * π ^ 2 * tanhc x ≤ 27 :=
    calc 4 * π ^ 2 * tanhc x ≤ 4 * 3.1416 ^ 2 * (0.8546 / (5 / 4)) :=
          mul_le_mul (by linarith) (h1.trans (div_le_div_of_nonneg_right h2 h0.le))
            (tanhc_pos x).le (by norm_num)
      _ ≤ 27 := by norm_num
  calc 4 * π ^ 2 * (x * tanhc x) = 4 * π ^ 2 * tanhc x * x := by ring
    _ ≤ 27 * x := mul_le_mul_of_nonneg_right h4 (h0.le.trans hx)

end PhysicsMath.Mathematics
