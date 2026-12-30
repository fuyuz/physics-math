module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrals over the line with a complex quadratic denominator

Lower bounds for `t² + w` with complex `w`, and the integrals of `(t² + w)⁻³` and `t² (t² + w)⁻³`
for every `w` that is not a nonpositive real number. Pure mathematics; no physical assumption is
used.

## Main results
- `exists_mul_one_add_sq_le_norm_sq_add`: `‖t² + w‖ ≥ c (1 + t²)`
- `integrable_mul_inv_sq_sub_pow`: absolute convergence over the line and a parameter
- `integral_inv_sq_add_pow_three`: `∫ dt/(t² + w)³ = (3π/8) w^(-5/2)`
- `integral_sq_mul_inv_sq_add_pow_three`: `∫ t² dt/(t² + w)³ = (π/8) w^(-3/2)`

- `integral_quadratic_mul_inv_sq_sub_pow_three`: the same for `t² - s` with `s` in the lower
  half plane and a quadratic polynomial in the numerator

The powers are the principal ones.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open MeasureTheory Filter Complex Metric Set
open scoped Real Topology

/-! ### Lower bounds -/

/-- A number `u - ε i` with `u ≥ 0` and `ε > 0` is at least a multiple of `1 + u` away from
zero. -/
theorem min_mul_one_add_le_norm_sub_mul_I {ε u : ℝ} (hu : 0 ≤ u) (hε : 0 < ε) :
    min ε 1 / 2 * (1 + u) ≤ ‖(u : ℂ) - ε * I‖ := by
  have h1 : u ≤ ‖(u : ℂ) - ε * I‖ := by
    have := abs_re_le_norm ((u : ℂ) - ε * I)
    simpa [abs_of_nonneg hu] using this
  have h2 : ε ≤ ‖(u : ℂ) - ε * I‖ := by
    have := abs_im_le_norm ((u : ℂ) - ε * I)
    simpa [abs_of_pos hε] using this
  have h3 : min ε 1 * u ≤ u := mul_le_of_le_one_left hu (min_le_right _ _)
  have h4 : min ε 1 ≤ ε := min_le_left _ _
  linarith

/-- Shifting a vector by a bounded amount changes `1 + ‖v‖²` by at most a constant factor. -/
theorem one_add_sq_norm_le_mul {E : Type*} [SeminormedAddCommGroup E] {v w : E} {C : ℝ}
    (hw : ‖w‖ ≤ C) : 1 + ‖v‖ ^ 2 ≤ (2 + 2 * C ^ 2) * (1 + ‖v + w‖ ^ 2) := by
  have h1 : ‖v‖ ≤ ‖v + w‖ + C := by
    have := norm_sub_le (v + w) w
    rw [add_sub_cancel_right] at this
    linarith
  have h2 : ‖v‖ ^ 2 ≤ (‖v + w‖ + C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖v + w‖ - C), sq_nonneg (C * ‖v + w‖), sq_nonneg C,
    sq_nonneg ‖v + w‖]

/-- For `w` outside the nonpositive real axis, `‖t² + w‖` grows at least like `1 + t²`. -/
theorem exists_mul_one_add_sq_le_norm_sq_add {w : ℂ} (hw : w ∈ slitPlane) :
    ∃ c > 0, ∀ t : ℝ, c * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 + w‖ := by
  have hr : 0 < ‖w‖ := norm_pos_iff.2 (slitPlane_ne_zero hw)
  have hpos : 0 < ‖w‖ + w.re := by
    rcases hw with h | h
    · linarith
    · have := abs_re_lt_norm.2 h
      linarith [neg_abs_le w.re]
  set k : ℝ := √((‖w‖ + w.re) / (2 * ‖w‖)) with hk
  have hk0 : 0 < k := Real.sqrt_pos.2 (div_pos hpos (by positivity))
  have hk2 : k ^ 2 = (‖w‖ + w.re) / (2 * ‖w‖) := Real.sq_sqrt (div_pos hpos (by positivity)).le
  refine ⟨k * min 1 ‖w‖, mul_pos hk0 (lt_min one_pos hr), fun t => ?_⟩
  have hmin : min 1 ‖w‖ * (1 + t ^ 2) ≤ t ^ 2 + ‖w‖ := by
    have h1 : min 1 ‖w‖ * t ^ 2 ≤ t ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg t) (min_le_left _ _)
    have h2 := min_le_right (1 : ℝ) ‖w‖
    linarith
  have key : (k * (t ^ 2 + ‖w‖)) ^ 2 ≤ ‖(t : ℂ) ^ 2 + w‖ ^ 2 := by
    have hn : ‖(t : ℂ) ^ 2 + w‖ ^ 2 = t ^ 4 + ‖w‖ ^ 2 + 2 * t ^ 2 * w.re := by
      rw [← ofReal_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply,
        normSq_apply, add_re, add_im,
        ofReal_re, ofReal_im]
      ring
    have hre : w.re ≤ ‖w‖ := re_le_norm w
    rw [mul_pow, hk2, hn, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.2 hre) (sq_nonneg (t ^ 2 - ‖w‖))]
  calc k * min 1 ‖w‖ * (1 + t ^ 2) = k * (min 1 ‖w‖ * (1 + t ^ 2)) := by ring
    _ ≤ k * (t ^ 2 + ‖w‖) := mul_le_mul_of_nonneg_left hmin hk0.le
    _ ≤ ‖(t : ℂ) ^ 2 + w‖ := (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 key

/-- `‖t² - (u - ε i)‖` grows at least like `1 + t²`, uniformly for `u ≤ B`. -/
theorem one_add_sq_le_mul_norm_sq_sub {t u B ε : ℝ} (hu : u ≤ B) (hε : 0 < ε) :
    1 + t ^ 2 ≤ max ((2 * B + 2) / ε) 2 * ‖(t : ℂ) ^ 2 - ((u : ℂ) - ε * I)‖ := by
  have h1 : t ^ 2 - u ≤ ‖(t : ℂ) ^ 2 - ((u : ℂ) - ε * I)‖ := by
    refine le_trans (le_of_eq ?_) (re_le_norm _)
    simp [← ofReal_pow]
  have h2 : ε ≤ ‖(t : ℂ) ^ 2 - ((u : ℂ) - ε * I)‖ := by
    have := abs_im_le_norm ((t : ℂ) ^ 2 - ((u : ℂ) - ε * I))
    simpa [← ofReal_pow, abs_of_pos hε] using this
  have hK : 0 ≤ max ((2 * B + 2) / ε) 2 := zero_le_two.trans (le_max_right _ _)
  rcases le_total (t ^ 2) (2 * B + 1) with h | h
  · calc 1 + t ^ 2 ≤ (2 * B + 2) / ε * ε := by
          rw [div_mul_cancel₀ _ hε.ne']
          linarith
      _ ≤ _ := mul_le_mul (le_max_left _ _) h2 hε.le hK
  · calc 1 + t ^ 2 ≤ 2 * (t ^ 2 - u) := by linarith
      _ ≤ _ := mul_le_mul (le_max_right _ _) h1 (by linarith [sq_nonneg t]) hK

/-- **Absolute convergence over `t` and a parameter** of `N/((t + τ)² - (u - iε))ⁿ` with
`n ≥ 2`, if the numerator grows at most quadratically in `t`, the shift `τ` is bounded and `u` is
bounded from above. -/
theorem integrable_mul_inv_sq_sub_pow {X : Type*} [MeasurableSpace X] {ν : MeasureTheory.Measure X}
    [MeasureTheory.IsFiniteMeasure ν] {ε A B C : ℝ} (hε : 0 < ε) {N : ℝ × X → ℂ} {τ u : X → ℝ}
    (hN : MeasureTheory.AEStronglyMeasurable N (MeasureTheory.volume.prod ν)) (hτ : Measurable τ)
    (hu : Measurable u) (hNb : ∀ t x, ‖N (t, x)‖ ≤ A * (1 + t ^ 2))
    (hτb : ∀ᵐ x ∂ν, |τ x| ≤ C) (hub : ∀ᵐ x ∂ν, u x ≤ B) {n : ℕ} (hn : 2 ≤ n) :
    MeasureTheory.Integrable (fun w : ℝ × X =>
        N w * ((((w.1 + τ w.2 : ℝ) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ n)
      (MeasureTheory.volume.prod ν) := by
  set K : ℝ := max ((2 * B + 2) / ε) 2 * (2 + 2 * C ^ 2) with hK
  have hK0 : 0 < K := mul_pos (two_pos.trans_le (le_max_right _ _)) (by positivity)
  have hmeas : Measurable fun w : ℝ × X =>
      ((((w.1 + τ w.2 : ℝ) : ℂ) ^ 2 - ((u w.2 : ℂ) - ε * I))⁻¹) ^ n := by
    fun_prop
  have hbound : MeasureTheory.Integrable (fun w : ℝ × X => A * K ^ n * (1 + w.1 ^ 2)⁻¹ * 1)
      (MeasureTheory.volume.prod ν) :=
    (integrable_inv_one_add_sq.const_mul _).mul_prod (MeasureTheory.integrable_const 1)
  refine hbound.mono' (hN.mul hmeas.aestronglyMeasurable) ?_
  have h1ae : ∀ᵐ w : ℝ × X ∂MeasureTheory.volume.prod ν, |τ w.2| ≤ C :=
    MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hτb
  have h2ae : ∀ᵐ w : ℝ × X ∂MeasureTheory.volume.prod ν, u w.2 ≤ B :=
    MeasureTheory.Measure.quasiMeasurePreserving_snd.ae hub
  filter_upwards [h1ae, h2ae] with w hτw huw
  obtain ⟨t, x⟩ := w
  dsimp only at hτw huw ⊢
  have hA0 : 0 ≤ A := by simpa using (norm_nonneg (N (0, x))).trans (hNb 0 x)
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  set z : ℂ := ((t + τ x : ℝ) : ℂ) ^ 2 - ((u x : ℂ) - ε * I) with hz
  have hD : 1 + t ^ 2 ≤ K * ‖z‖ := by
    have h2 := one_add_sq_norm_le_mul (v := t) (w := τ x) (C := C) hτw
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h2
    have h3 := one_add_sq_le_mul_norm_sq_sub (t := t + τ x) huw hε
    refine (h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))).trans_eq ?_
    rw [hK, hz]
    ring
  have hzi : ‖z⁻¹‖ ≤ K * (1 + t ^ 2)⁻¹ := by
    have h2 : 0 < ‖z‖ := pos_of_mul_pos_right (h1.trans_le hD) hK0.le
    rw [norm_inv, ← div_eq_mul_inv, le_div_iff₀ h1, inv_mul_le_iff₀ h2, mul_comm]
    exact hD
  have hle : (1 + t ^ 2) * ((1 + t ^ 2)⁻¹) ^ n ≤ (1 + t ^ 2)⁻¹ := by
    have h0 : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg t))
    calc (1 + t ^ 2) * ((1 + t ^ 2)⁻¹) ^ n ≤ (1 + t ^ 2) * ((1 + t ^ 2)⁻¹) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h0 hn) h1.le
      _ = (1 + t ^ 2)⁻¹ := by field_simp
  rw [norm_mul, norm_pow, mul_one]
  calc ‖N (t, x)‖ * ‖z⁻¹‖ ^ n ≤ A * (1 + t ^ 2) * (K * (1 + t ^ 2)⁻¹) ^ n :=
        mul_le_mul (hNb t x) (pow_le_pow_left₀ (norm_nonneg _) hzi n) (by positivity)
          (mul_nonneg hA0 h1.le)
    _ = A * K ^ n * ((1 + t ^ 2) * ((1 + t ^ 2)⁻¹) ^ n) := by
        rw [mul_pow]
        ring
    _ ≤ A * K ^ n * (1 + t ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_left hle (mul_nonneg hA0 (pow_nonneg hK0.le n))

/-- The powers of `-s` for `s` in the lower half plane. -/
theorem neg_cpow_of_im_neg {s : ℂ} (hs : s.im < 0) (c : ℂ) :
    (-s) ^ c = s ^ c * exp (π * I * c) := by
  have h0 : s ≠ 0 := fun h => by simp [h] at hs
  have hlog : log (-s) = log s + π * I := by
    rw [log, log, norm_neg, arg_neg_eq_arg_add_pi_of_im_neg hs, ofReal_add, add_mul, add_assoc]
  rw [cpow_def_of_ne_zero (neg_ne_zero.2 h0), cpow_def_of_ne_zero h0, hlog, add_mul, exp_add]

/-! ### The integrals -/

/-- `t² + w` does not vanish for `w` off the negative half line. -/
theorem sq_add_ne_zero {w : ℂ} (hw : w ∈ slitPlane) (t : ℝ) : (t : ℂ) ^ 2 + w ≠ 0 := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  exact norm_pos_iff.1 ((mul_pos hc (by positivity)).trans_le (h t))

private theorem continuous_inv_sq_add_pow {w : ℂ} (hw : w ∈ slitPlane) (n : ℕ) :
    Continuous fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ n :=
  (Continuous.inv₀ (by fun_prop) (sq_add_ne_zero hw)).pow n

/-- A bound `c (1 + t²) ≤ ‖z‖` controls the powers of `z⁻¹` by `(1 + t²)⁻¹`. -/
theorem norm_inv_pow_le_of_mul_one_add_sq_le {z : ℂ} {c t : ℝ} (hc : 0 < c)
    (h : c * (1 + t ^ 2) ≤ ‖z‖) {n : ℕ} (hn : 1 ≤ n) :
    ‖(z⁻¹) ^ n‖ ≤ (c⁻¹) ^ n * (1 + t ^ 2)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
  have h2 : ‖z⁻¹‖ ≤ c⁻¹ * (1 + t ^ 2)⁻¹ := by
    rw [norm_inv, ← mul_inv]
    exact inv_anti₀ (mul_pos hc h1) h
  calc ‖(z⁻¹) ^ n‖ = ‖z⁻¹‖ ^ n := norm_pow _ _
    _ ≤ (c⁻¹ * (1 + t ^ 2)⁻¹) ^ n := pow_le_pow_left₀ (norm_nonneg _) h2 _
    _ = (c⁻¹) ^ n * ((1 + t ^ 2)⁻¹) ^ n := mul_pow _ _ _
    _ ≤ (c⁻¹) ^ n * (1 + t ^ 2)⁻¹ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ (by nlinarith))
          (Nat.one_le_iff_ne_zero.1 hn)

private theorem integrable_inv_sq_add_pow {w : ℂ} (hw : w ∈ slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    Integrable fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ n := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  exact (integrable_inv_one_add_sq.const_mul ((c⁻¹) ^ n)).mono'
    (continuous_inv_sq_add_pow hw n).aestronglyMeasurable
    (ae_of_all _ fun t => norm_inv_pow_le_of_mul_one_add_sq_le hc (h t) hn)

/-- `t²/(t² + w)^(n+1) = (t² + w)^(-n) - w (t² + w)^(-n-1)`. -/
private theorem sq_mul_inv_pow {w : ℂ} (hw : w ∈ slitPlane) (n : ℕ) (t : ℝ) :
    (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1)
      = (((t : ℂ) ^ 2 + w)⁻¹) ^ n - w * (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1) := by
  have h := mul_inv_cancel₀ (sq_add_ne_zero hw t)
  rw [pow_succ]
  linear_combination (((t : ℂ) ^ 2 + w)⁻¹) ^ n * h

private theorem integrable_sq_mul_inv_pow {w : ℂ} (hw : w ∈ slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    Integrable fun t : ℝ => (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1) := by
  refine (integrable_congr (ae_of_all _ fun t => sq_mul_inv_pow hw n t)).2 ?_
  exact (integrable_inv_sq_add_pow hw hn).sub
    ((integrable_inv_sq_add_pow hw (Nat.le_succ_of_le hn)).const_mul w)

/-- The reduction formula `2 n w ∫ (t² + w)^(-n-1) = (2 n - 1) ∫ (t² + w)^(-n)`, from
integration by parts. -/
private theorem integral_reduction {w : ℂ} (hw : w ∈ slitPlane) {n : ℕ} (hn : 1 ≤ n) :
    2 * n * w * ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1)
      = (2 * n - 1) * ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ n := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  have hderiv : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (t : ℂ) * (((t : ℂ) ^ 2 + w)⁻¹) ^ n)
      ((1 - 2 * n) * (((t : ℂ) ^ 2 + w)⁻¹) ^ n
        + 2 * n * w * (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1)) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h2 := ((h1.pow 2).add_const w).inv (sq_add_ne_zero hw t)
    refine (h1.mul (h2.pow n)).congr_deriv ?_
    have h3 := sq_mul_inv_pow hw n t
    have h4 : (((t : ℂ) ^ 2 + w)⁻¹) ^ (n - 1) * (((t : ℂ) ^ 2 + w)⁻¹) ^ 2
        = (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1) := by
      rw [← pow_add]
      congr 1
      omega
    simp only [Pi.pow_apply, Pi.inv_apply, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one,
      mul_one, one_mul]
    rw [div_eq_mul_inv, ← inv_pow]
    linear_combination (-2 * n : ℂ) * h3 - 2 * n * (t : ℂ) ^ 2 * h4
  have hint : Integrable fun t : ℝ => (1 - 2 * n) * (((t : ℂ) ^ 2 + w)⁻¹) ^ n
      + 2 * n * w * (((t : ℂ) ^ 2 + w)⁻¹) ^ (n + 1) :=
    ((integrable_inv_sq_add_pow hw hn).const_mul _).add
      ((integrable_inv_sq_add_pow hw (Nat.le_succ_of_le hn)).const_mul _)
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * (((t : ℂ) ^ 2 + w)⁻¹) ^ n) (cocompact ℝ)
      (𝓝 0) := by
    have h0 : Tendsto (fun t : ℝ => (c⁻¹) ^ n * ‖t‖⁻¹) (cocompact ℝ) (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp
        (tendsto_norm_cocompact_atTop (E := ℝ))).const_mul ((c⁻¹) ^ n)
      rwa [mul_zero] at this
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [(isCompact_singleton (x := (0 : ℝ))).compl_mem_cocompact] with t ht
    have ht0 : 0 < |t| := abs_pos.2 ht
    have h1 : (0 : ℝ) < 1 + t ^ 2 := by positivity
    have h2 : ‖((t : ℂ) ^ 2 + w)⁻¹‖ ≤ c⁻¹ * (1 + t ^ 2)⁻¹ := by
      rw [norm_inv, ← mul_inv]
      exact inv_anti₀ (mul_pos hc h1) (h t)
    have h3 : t ^ 2 ≤ (1 + t ^ 2) ^ n := by
      have := le_self_pow₀ (a := 1 + t ^ 2) (by nlinarith) (Nat.one_le_iff_ne_zero.1 hn)
      linarith
    have h4 : |t| * ((1 + t ^ 2)⁻¹) ^ n ≤ |t|⁻¹ := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (pow_pos h1 n), inv_mul_eq_div,
        le_div_iff₀ ht0, ← sq, sq_abs]
      exact h3
    rw [norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    calc |t| * ‖((t : ℂ) ^ 2 + w)⁻¹‖ ^ n ≤ |t| * (c⁻¹ * (1 + t ^ 2)⁻¹) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) ht0.le
      _ = (c⁻¹) ^ n * (|t| * ((1 + t ^ 2)⁻¹) ^ n) := by ring
      _ ≤ (c⁻¹) ^ n * |t|⁻¹ := mul_le_mul_of_nonneg_left h4 (by positivity)
  have key := integral_of_hasDerivAt_of_tendsto hderiv hint
    (hlim.mono_left atBot_le_cocompact) (hlim.mono_left atTop_le_cocompact)
  rw [sub_zero] at key
  rw [integral_add ((integrable_inv_sq_add_pow hw hn).const_mul _)
    ((integrable_inv_sq_add_pow hw (Nat.le_succ_of_le hn)).const_mul _), integral_const_mul,
    integral_const_mul] at key
  linear_combination key

private theorem integral_inv_sq_add_one_pow_three :
    ∫ t : ℝ, (((t : ℂ) ^ 2 + 1)⁻¹) ^ 3 = 3 * (π : ℂ) / 8 := by
  have h1 : ∫ t : ℝ, (((t : ℂ) ^ 2 + 1)⁻¹) ^ 1 = (π : ℂ) := by
    rw [← integral_univ_inv_one_add_sq, ← integral_complex_ofReal]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    simp only [pow_one, ofReal_inv, ofReal_add, ofReal_one, ofReal_pow, add_comm]
  have r1 := integral_reduction one_mem_slitPlane (le_refl 1)
  have r2 := integral_reduction one_mem_slitPlane one_le_two
  norm_num only [h1] at r1 r2
  linear_combination r2 / 4 + 3 / 8 * r1

/-- `d/dw ∫ (t² + w)⁻³ = -3 ∫ (t² + w)⁻⁴`. -/
private theorem hasDerivAt_integral_inv_sq_add_pow_three {w : ℂ} (hw : w ∈ slitPlane) :
    HasDerivAt (fun w : ℂ => ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 3)
      (-3 * ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 4) w := by
  obtain ⟨c, hc, h⟩ := exists_mul_one_add_sq_le_norm_sq_add hw
  have hmem : ball w (c / 2) ∈ 𝓝 w := ball_mem_nhds _ (half_pos hc)
  have hlow : ∀ t : ℝ, ∀ z ∈ ball w (c / 2), c / 2 * (1 + t ^ 2) ≤ ‖(t : ℂ) ^ 2 + z‖ := by
    intro t z hz
    have h1 : ‖z - w‖ < c / 2 := mem_ball_iff_norm.1 hz
    have h2 := norm_sub_norm_le ((t : ℂ) ^ 2 + w) ((t : ℂ) ^ 2 + z)
    rw [add_sub_add_left_eq_sub, norm_sub_rev] at h2
    have h3 := h t
    have h4 : 0 ≤ c * t ^ 2 := mul_nonneg hc.le (sq_nonneg t)
    linarith
  have hne : ∀ t : ℝ, ∀ z ∈ ball w (c / 2), (t : ℂ) ^ 2 + z ≠ 0 := fun t z hz =>
    norm_pos_iff.1 ((mul_pos (half_pos hc) (by positivity)).trans_le (hlow t z hz))
  rw [← integral_const_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun (z : ℂ) (t : ℝ) => (((t : ℂ) ^ 2 + z)⁻¹) ^ 3)
    (F' := fun (z : ℂ) (t : ℝ) => -3 * (((t : ℂ) ^ 2 + z)⁻¹) ^ 4)
    (bound := fun t => 3 * ((c / 2)⁻¹) ^ 4 * (1 + t ^ 2)⁻¹) hmem ?_
    (integrable_inv_sq_add_pow hw (by norm_num))
    ((continuous_inv_sq_add_pow hw 4).aestronglyMeasurable.const_mul _) ?_
    (integrable_inv_one_add_sq.const_mul _) ?_).2
  · filter_upwards [hmem] with z hz
    exact ((Continuous.inv₀ (by fun_prop) fun t => hne t z hz).pow 3).aestronglyMeasurable
  · refine ae_of_all _ fun t z hz => ?_
    rw [norm_mul, norm_neg, RCLike.norm_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_inv_pow_le_of_mul_one_add_sq_le (half_pos hc) (hlow t z hz) (by norm_num))
      (by norm_num)
  · refine ae_of_all _ fun t z hz => ?_
    have h1 := (((hasDerivAt_id z).const_add ((t : ℂ) ^ 2)).inv (hne t z hz)).pow 3
    refine h1.congr_deriv ?_
    simp only [Pi.inv_apply, id, Nat.cast_ofNat, Nat.add_one_sub_one]
    rw [div_eq_mul_inv, ← inv_pow]
    ring

/-- **`∫ dt/(t² + w)³ = (3π/8) w^(-5/2)`** for `w` outside the nonpositive real axis. -/
theorem integral_inv_sq_add_pow_three {w : ℂ} (hw : w ∈ slitPlane) :
    ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 = 3 * (π : ℂ) / 8 * w ^ (-(5 / 2) : ℂ) := by
  set F : ℂ → ℂ := fun w => w ^ (5 / 2 : ℂ) * ∫ t : ℝ, (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 with hF
  have hF' : ∀ z ∈ slitPlane, HasDerivAt F 0 z := by
    intro z hz
    have hz0 : z ≠ 0 := slitPlane_ne_zero hz
    have h1 := ((hasDerivAt_id z).cpow_const (c := (5 / 2 : ℂ)) hz).mul
      (hasDerivAt_integral_inv_sq_add_pow_three hz)
    refine h1.congr_deriv ?_
    have r := integral_reduction hz (n := 3) (by norm_num)
    have e : z ^ (5 / 2 : ℂ) = z ^ (5 / 2 - 1 : ℂ) * z := by
      nth_rewrite 3 [← cpow_one z]
      rw [← cpow_add _ _ hz0, sub_add_cancel]
    simp only [id, mul_one]
    rw [e]
    norm_num only at r ⊢
    linear_combination (-(z ^ (3 / 2 : ℂ)) / 2) * r
  have hconst : F w = F 1 :=
    isOpen_slitPlane.is_const_of_deriv_eq_zero
      (starConvex_one_slitPlane.isPathConnected one_mem_slitPlane).isConnected.isPreconnected
      (fun z hz => (hF' z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hF' z hz).deriv) hw one_mem_slitPlane
  simp only [hF, one_cpow, one_mul, integral_inv_sq_add_one_pow_three] at hconst
  rw [← hconst, mul_comm (w ^ (5 / 2 : ℂ)), mul_assoc,
    ← cpow_add _ _ (slitPlane_ne_zero hw), add_neg_cancel, cpow_zero, mul_one]

/-- **`∫ t² dt/(t² + w)³ = (π/8) w^(-3/2)`** for `w` outside the nonpositive real axis. -/
theorem integral_sq_mul_inv_sq_add_pow_three {w : ℂ} (hw : w ∈ slitPlane) :
    ∫ t : ℝ, (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 = (π : ℂ) / 8 * w ^ (-(3 / 2) : ℂ) := by
  have h0 : w ≠ 0 := slitPlane_ne_zero hw
  have e : w ^ (-(3 / 2) : ℂ) = w ^ (-(5 / 2) : ℂ) * w := by
    nth_rewrite 3 [← cpow_one w]
    rw [← cpow_add _ _ h0]
    norm_num
  have r := integral_reduction hw (n := 2) one_le_two
  rw [integral_congr_ae (ae_of_all _ fun t => sq_mul_inv_pow hw 2 t),
    integral_sub (integrable_inv_sq_add_pow hw one_le_two)
      ((integrable_inv_sq_add_pow hw (by norm_num)).const_mul w), integral_const_mul, e,
    integral_inv_sq_add_pow_three hw]
  norm_num only at r
  rw [integral_inv_sq_add_pow_three hw] at r
  linear_combination (-(1 / 3 : ℂ)) * r

/-- The integrands of the two integrals above and the odd one are integrable. -/
theorem integrable_pow_mul_inv_sq_add_pow_three {w : ℂ} (hw : w ∈ slitPlane) {k : ℕ}
    (hk : k ≤ 2) : Integrable fun t : ℝ => (t : ℂ) ^ k * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 := by
  have h0 : Integrable fun t : ℝ => (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 :=
    integrable_inv_sq_add_pow hw (by norm_num)
  have h2 : Integrable fun t : ℝ => (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 :=
    integrable_sq_mul_inv_pow hw one_le_two
  refine (h0.norm.add h2.norm).mono'
    ((by fun_prop : Continuous fun t : ℝ => (t : ℂ) ^ k).mul
      (continuous_inv_sq_add_pow hw 3)).aestronglyMeasurable (ae_of_all _ fun t => ?_)
  have h1 : |t| ^ k ≤ 1 + |t| ^ 2 := by
    interval_cases k <;> nlinarith [abs_nonneg t, sq_nonneg (|t| - 1)]
  rw [Pi.add_apply, norm_mul _ ((((t : ℂ) ^ 2 + w)⁻¹) ^ 3), norm_mul ((t : ℂ) ^ 2),
    norm_pow (t : ℂ), norm_pow (t : ℂ), norm_real, Real.norm_eq_abs]
  calc |t| ^ k * _ ≤ (1 + |t| ^ 2) * ‖(((t : ℂ) ^ 2 + w)⁻¹) ^ 3‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = _ := by ring

/-- The odd integral vanishes. -/
theorem integral_mul_inv_sq_add_pow_three (w : ℂ) :
    ∫ t : ℝ, (t : ℂ) * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3 = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => (t : ℂ) * (((t : ℂ) ^ 2 + w)⁻¹) ^ 3) volume
  simp only [ofReal_neg, neg_sq, neg_mul, integral_neg] at h
  exact CharZero.neg_eq_self_iff.1 h

/-! ### Denominators `t² - s` with `s` in the lower half plane -/

private theorem neg_mem_slitPlane_of_im_neg {s : ℂ} (hs : s.im < 0) : -s ∈ slitPlane :=
  Or.inr (by rw [neg_im]; exact (neg_pos.2 hs).ne')

private theorem exp_neg_five_halves : exp (π * I * (-(5 / 2))) = -I := by
  have h : (π : ℂ) * I * (-(5 / 2)) = -(π / 2 * I) + -(2 * π * I) := by ring
  rw [h, exp_add, exp_neg, exp_neg, exp_pi_div_two_mul_I, exp_two_pi_mul_I, inv_I, inv_one,
    mul_one]

/-- `e^{-3πi/2} = i`. -/
theorem exp_neg_three_halves : exp (π * I * (-(3 / 2))) = I := by
  have h : (π : ℂ) * I * (-(3 / 2)) = π / 2 * I + -(2 * π * I) := by ring
  rw [h, exp_add, exp_neg, exp_pi_div_two_mul_I, exp_two_pi_mul_I, inv_one, mul_one]

/-- `∫ dt/(t² - s)³ = -(3πi/8) s^(-5/2)` for `s` in the lower half plane. -/
theorem integral_inv_sq_sub_pow_three {s : ℂ} (hs : s.im < 0) :
    ∫ t : ℝ, (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 = -(3 * π * I / 8) * s ^ (-(5 / 2) : ℂ) := by
  simp only [sub_eq_add_neg _ s]
  rw [integral_inv_sq_add_pow_three (neg_mem_slitPlane_of_im_neg hs), neg_cpow_of_im_neg hs,
    exp_neg_five_halves]
  ring

/-- `∫ t² dt/(t² - s)³ = (πi/8) s^(-3/2)` for `s` in the lower half plane. -/
theorem integral_sq_mul_inv_sq_sub_pow_three {s : ℂ} (hs : s.im < 0) :
    ∫ t : ℝ, (t : ℂ) ^ 2 * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 = π * I / 8 * s ^ (-(3 / 2) : ℂ) := by
  simp only [sub_eq_add_neg _ s]
  rw [integral_sq_mul_inv_sq_add_pow_three (neg_mem_slitPlane_of_im_neg hs),
    neg_cpow_of_im_neg hs, exp_neg_three_halves]
  ring

/-- **The integral over `t` of a quadratic polynomial divided by `(t² - s)³`**, for `s` in the
lower half plane. -/
theorem integral_quadratic_mul_inv_sq_sub_pow_three {s : ℂ} (hs : s.im < 0) (c₀ c₁ c₂ : ℂ) :
    ∫ t : ℝ, (c₀ + c₁ * t + c₂ * t ^ 2) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3
      = -(3 * π * I / 8) * c₀ * s ^ (-(5 / 2) : ℂ) + π * I / 8 * c₂ * s ^ (-(3 / 2) : ℂ) := by
  have h : ∀ k ≤ 2, Integrable fun t : ℝ => (t : ℂ) ^ k * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 := by
    intro k hk
    simp only [sub_eq_add_neg _ s]
    exact integrable_pow_mul_inv_sq_add_pow_three (neg_mem_slitPlane_of_im_neg hs) hk
  have h0 := (h 0 (by norm_num)).const_mul c₀
  have h1 := (h 1 (by norm_num)).const_mul c₁
  have h2 := (h 2 le_rfl).const_mul c₂
  simp only [pow_zero, one_mul] at h0
  simp only [pow_one] at h1
  have hodd : ∫ t : ℝ, (t : ℂ) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 = 0 := by
    simp only [sub_eq_add_neg _ s]
    exact integral_mul_inv_sq_add_pow_three _
  have e : ∀ t : ℝ, (c₀ + c₁ * t + c₂ * t ^ 2) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3
      = c₀ * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3 + c₁ * ((t : ℂ) * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3)
        + c₂ * ((t : ℂ) ^ 2 * (((t : ℂ) ^ 2 - s)⁻¹) ^ 3) := fun t => by ring
  simp only [e]
  rw [integral_add (h0.fun_add h1) h2, integral_add h0 h1, integral_const_mul,
    integral_const_mul, integral_const_mul, hodd, integral_inv_sq_sub_pow_three hs,
    integral_sq_mul_inv_sq_sub_pow_three hs]
  ring

end PhysicsMath.Mathematics
