module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.PlaneDerivatives
public import PhysicsMath.Mathematics.Wirtinger

/-!
# Inequalities for functions on an interval

The one-dimensional inequalities that the estimates in a layer between two walls use. Pure
analysis; no physical assumption is used.

## Main results
- `sq_intervalIntegral_mul_le`: `(∫ k g)² ≤ ∫ k ∫ k g²` for a weight `k ≥ 0`
- `sq_intervalIntegral_le`: `(∫ g)² ≤ (b - a) ∫ g²`
- `sq_le_mul_integral_sq_deriv_left`, `_right`: `f(z)² ≤ (z - a) ∫ₐᶻ f'²` if `f a = 0`
- `abs_integral_mul_le_left`, `_right`: for `f`, `g` that vanish at one end,
  `|∫ f g| ≤ (b - a)²/4 (s ∫ f'² + s⁻¹ ∫ g'²)`
- `integral_sq_le_of_integral_eq_zero`: `∫ f² ≤ ∫ f'²` on `[0, 1]` for `f` with mean zero
- `sq_le_abs_mul_integral_sq_deriv`: the same for a periodic function, on both sides of its zero
- `sq_wirtinger_second`: `(π/h)⁴ ∫ f² ≤ ∫ f''²` for `f` that vanishes at both ends
-/

@[expose] public section

open MeasureTheory Set intervalIntegral Real

namespace PhysicsMath.Mathematics

variable {f g : ℝ → ℝ} {a b z : ℝ}

/-- **The inequality of Cauchy and Schwarz** with a weight `k ≥ 0`. -/
theorem sq_intervalIntegral_mul_le {k : ℝ → ℝ} (hk : Continuous k) (hg : Continuous g)
    (hk0 : ∀ x, 0 ≤ k x) (hab : a ≤ b) :
    (∫ x in a..b, k x * g x) ^ 2 ≤ (∫ x in a..b, k x) * ∫ x in a..b, k x * g x ^ 2 := by
  have h : ∀ c : ℝ, 0 ≤ (∫ x in a..b, k x) * (c * c) + (-2 * ∫ x in a..b, k x * g x) * c
      + ∫ x in a..b, k x * g x ^ 2 := fun c => by
    have h0 : 0 ≤ ∫ x in a..b, k x * (g x - c) ^ 2 :=
      integral_nonneg hab fun x _ => mul_nonneg (hk0 x) (sq_nonneg _)
    have e : (fun x => k x * (g x - c) ^ 2)
        = fun x => k x * g x ^ 2 - 2 * c * (k x * g x) + c ^ 2 * k x := by
      funext x
      ring
    rw [e, integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h0
    linear_combination h0
  have := discrim_le_zero h
  rw [discrim] at this
  linear_combination this / 4

/-- **The inequality of Cauchy and Schwarz** against the constant function. -/
theorem sq_intervalIntegral_le (hg : Continuous g) (hab : a ≤ b) :
    (∫ x in a..b, g x) ^ 2 ≤ (b - a) * ∫ x in a..b, g x ^ 2 := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  have hba : 0 < b - a := sub_pos.2 hlt
  set c := (∫ x in a..b, g x) / (b - a) with hc
  have h0 : 0 ≤ ∫ x in a..b, (g x - c) ^ 2 := integral_nonneg hab fun _ _ => sq_nonneg _
  have h1 : ∫ x in a..b, (g x - c) ^ 2
      = (∫ x in a..b, g x ^ 2) - 2 * c * (∫ x in a..b, g x) + c ^ 2 * (b - a) := by
    have e : (fun x => (g x - c) ^ 2) = fun x => g x ^ 2 - 2 * c * g x + c ^ 2 := by
      funext x
      ring
    have i1 : IntervalIntegrable (fun x => g x ^ 2) volume a b :=
      (hg.pow 2).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun x => 2 * c * g x) volume a b :=
      (continuous_const.mul hg).intervalIntegrable _ _
    rw [e, intervalIntegral.integral_add (i1.sub i2) intervalIntegrable_const,
      intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have h2 : (∫ x in a..b, g x) = c * (b - a) := by
    rw [hc, div_mul_cancel₀ _ hba.ne']
  rw [h1, h2] at h0
  rw [h2]
  have h3 : c ^ 2 * (b - a) ≤ ∫ x in a..b, g x ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hba.le]

theorem sq_le_mul_integral_sq_deriv_left (hf : ContDiff ℝ 1 f) (h0 : f a = 0) (hz : a ≤ z) :
    f z ^ 2 ≤ (z - a) * ∫ x in a..z, deriv f x ^ 2 := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h := integral_deriv_eq_sub (a := a) (b := z) (f := f)
    (fun x _ => hf.differentiable one_ne_zero x) (hf'.intervalIntegrable _ _)
  rw [h0, sub_zero] at h
  exact h ▸ sq_intervalIntegral_le hf' hz

theorem sq_le_mul_integral_sq_deriv_right (hf : ContDiff ℝ 1 f) (h0 : f b = 0) (hz : z ≤ b) :
    f z ^ 2 ≤ (b - z) * ∫ x in z..b, deriv f x ^ 2 := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have h := integral_deriv_eq_sub (a := z) (b := b) (f := f)
    (fun x _ => hf.differentiable one_ne_zero x) (hf'.intervalIntegrable _ _)
  rw [h0, zero_sub] at h
  rw [← neg_sq (f z), ← h]
  exact sq_intervalIntegral_le hf' hz

private theorem integral_sq_le_of_bound (hf : Continuous f) (hab : a ≤ b) {w : ℝ → ℝ} {D : ℝ}
    (hw : Continuous w) (hwi : ∫ x in a..b, w x = (b - a) ^ 2 / 2)
    (h : ∀ x ∈ Icc a b, f x ^ 2 ≤ w x * D) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 / 2 * D := by
  refine (integral_mono_on hab ((hf.pow 2).intervalIntegrable _ _)
    ((hw.mul continuous_const).intervalIntegrable _ _) h).trans_eq ?_
  simp only [Pi.mul_apply]
  rw [intervalIntegral.integral_mul_const, hwi]

theorem integral_sq_le_of_left_zero (hf : ContDiff ℝ 1 f) (h0 : f a = 0) (hab : a ≤ b) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 / 2 * ∫ x in a..b, deriv f x ^ 2 := by
  have hf' : Continuous fun x => deriv f x ^ 2 := (hf.continuous_deriv le_rfl).pow 2
  refine integral_sq_le_of_bound hf.continuous hab (w := fun x => x - a)
    (by fun_prop) ?_ fun x hx => ?_
  · rw [intervalIntegral.integral_comp_sub_right (fun x => x), integral_id]
    ring
  · refine (sq_le_mul_integral_sq_deriv_left hf h0 hx.1).trans
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hx.1))
    exact integral_mono_interval le_rfl hx.1 hx.2 (ae_of_all _ fun _ => sq_nonneg _)
      (hf'.intervalIntegrable _ _)

theorem integral_sq_le_of_right_zero (hf : ContDiff ℝ 1 f) (h0 : f b = 0) (hab : a ≤ b) :
    ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 / 2 * ∫ x in a..b, deriv f x ^ 2 := by
  have hf' : Continuous fun x => deriv f x ^ 2 := (hf.continuous_deriv le_rfl).pow 2
  refine integral_sq_le_of_bound hf.continuous hab (w := fun x => b - x)
    (by fun_prop) ?_ fun x hx => ?_
  · rw [intervalIntegral.integral_comp_sub_left (fun x => x), integral_id]
    ring
  · refine (sq_le_mul_integral_sq_deriv_right hf h0 hx.2).trans
      (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hx.2))
    exact integral_mono_interval hx.1 hx.2 le_rfl (ae_of_all _ fun _ => sq_nonneg _)
      (hf'.intervalIntegrable _ _)

/-- A product is bounded by the weighted squares of its factors. -/
theorem abs_integral_mul_le (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b) {s : ℝ}
    (hs : 0 < s) :
    |∫ x in a..b, f x * g x|
      ≤ (s * (∫ x in a..b, f x ^ 2) + s⁻¹ * ∫ x in a..b, g x ^ 2) / 2 := by
  have i1 : IntervalIntegrable (fun x => s * f x ^ 2) volume a b :=
    (continuous_const.mul (hf.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => s⁻¹ * g x ^ 2) volume a b :=
    (continuous_const.mul (hg.pow 2)).intervalIntegrable _ _
  have key : ∀ x, |f x * g x| ≤ (s * f x ^ 2 + s⁻¹ * g x ^ 2) / 2 := fun x => by
    have h := two_mul_le_add_sq (√s * |f x|) (√s⁻¹ * |g x|)
    have e : √s * √s⁻¹ = 1 := by
      rw [← Real.sqrt_mul hs.le, mul_inv_cancel₀ hs.ne', Real.sqrt_one]
    have e2 : 2 * (√s * |f x|) * (√s⁻¹ * |g x|) = 2 * |f x * g x| := by
      rw [abs_mul]
      linear_combination (2 * |f x| * |g x|) * e
    rw [e2, mul_pow, mul_pow, sq_sqrt hs.le, sq_sqrt (inv_nonneg.2 hs.le), sq_abs, sq_abs] at h
    linarith
  refine (abs_integral_le_integral_abs hab).trans ((integral_mono_on hab
    ((hf.mul hg).abs.intervalIntegrable _ _) ((i1.add i2).div_const 2)
    fun x _ => key x).trans_eq ?_)
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

private theorem abs_integral_mul_le_of_sq (hf : Continuous f) (hg : Continuous g) (hab : a ≤ b)
    {s F G : ℝ} (hs : 0 < s) (hF : ∫ x in a..b, f x ^ 2 ≤ (b - a) ^ 2 / 2 * F)
    (hG : ∫ x in a..b, g x ^ 2 ≤ (b - a) ^ 2 / 2 * G) :
    |∫ x in a..b, f x * g x| ≤ (b - a) ^ 2 / 4 * (s * F + s⁻¹ * G) := by
  refine (abs_integral_mul_le hf hg hab hs).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hF hs.le
  have h2 := mul_le_mul_of_nonneg_left hG (inv_nonneg.2 hs.le)
  linarith

theorem abs_integral_mul_le_left (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf0 : f a = 0)
    (hg0 : g a = 0) (hab : a ≤ b) {s : ℝ} (hs : 0 < s) :
    |∫ x in a..b, f x * g x| ≤ (b - a) ^ 2 / 4
      * (s * (∫ x in a..b, deriv f x ^ 2) + s⁻¹ * ∫ x in a..b, deriv g x ^ 2) :=
  abs_integral_mul_le_of_sq hf.continuous hg.continuous hab hs
    (integral_sq_le_of_left_zero hf hf0 hab) (integral_sq_le_of_left_zero hg hg0 hab)

theorem abs_integral_mul_le_right (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g) (hf0 : f b = 0)
    (hg0 : g b = 0) (hab : a ≤ b) {s : ℝ} (hs : 0 < s) :
    |∫ x in a..b, f x * g x| ≤ (b - a) ^ 2 / 4
      * (s * (∫ x in a..b, deriv f x ^ 2) + s⁻¹ * ∫ x in a..b, deriv g x ^ 2) :=
  abs_integral_mul_le_of_sq hf.continuous hg.continuous hab hs
    (integral_sq_le_of_right_zero hf hf0 hab) (integral_sq_le_of_right_zero hg hg0 hab)

/-- **Poincaré's inequality** on `[0, 1]` for a function with mean zero. -/
theorem integral_sq_le_of_integral_eq_zero (hf : ContDiff ℝ 1 f)
    (h0 : ∫ x in (0 : ℝ)..1, f x = 0) :
    ∫ x in (0 : ℝ)..1, f x ^ 2 ≤ ∫ x in (0 : ℝ)..1, deriv f x ^ 2 := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv le_rfl
  set D := ∫ x in (0 : ℝ)..1, deriv f x ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg zero_le_one fun _ _ => sq_nonneg _
  have hdiff : ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ √D := by
    intro x hx y hy
    have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y ≤ 1 → (f y - f x) ^ 2 ≤ D := by
      intro x y hx hxy hy
      have h := integral_deriv_eq_sub (a := x) (b := y) (f := f)
        (fun t _ => hf.differentiable one_ne_zero t) (hf'.intervalIntegrable _ _)
      have h2 := sq_intervalIntegral_le hf' hxy
      rw [h] at h2
      have h3 : ∫ t in x..y, deriv f t ^ 2 ≤ D :=
        integral_mono_interval hx hxy hy (ae_of_all _ fun _ => sq_nonneg _)
          ((hf'.pow 2).intervalIntegrable _ _)
      have h4 : 0 ≤ ∫ t in x..y, deriv f t ^ 2 := integral_nonneg hxy fun _ _ => sq_nonneg _
      exact h2.trans ((mul_le_of_le_one_left h4 (by linarith)).trans h3)
    refine Real.abs_le_sqrt ?_
    rcases le_total x y with hxy | hxy
    · have := key x y hx.1 hxy hy.2
      linear_combination this
    · exact key y x hy.1 hxy hx.2
  have hpt : ∀ x ∈ Icc (0 : ℝ) 1, f x ^ 2 ≤ D := by
    intro x hx
    have hfx : f x = ∫ y in (0 : ℝ)..1, (f x - f y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (hf.continuous.intervalIntegrable _ _), h0]
      simp
    have h : ‖∫ y in (0 : ℝ)..1, (f x - f y)‖ ≤ √D * |1 - 0| :=
      norm_integral_le_of_norm_le_const fun y hy =>
        hdiff x hx y (by
          rw [uIoc_of_le zero_le_one] at hy
          exact Ioc_subset_Icc_self hy)
    rw [← hfx, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at h
    have := pow_le_pow_left₀ (abs_nonneg _) h 2
    rwa [sq_abs, sq_sqrt hD0] at this
  refine (integral_mono_on zero_le_one ((hf.continuous.pow 2).intervalIntegrable _ _)
    intervalIntegrable_const hpt).trans_eq ?_
  simp

/-- **Wirtinger's inequality for the second derivative**: `(π/h)⁴ ∫ f² ≤ ∫ f''²` for a `C²`
function that vanishes at both ends of `[0, h]`. -/
theorem sq_wirtinger_second (hf : ContDiff ℝ 2 f) {h : ℝ} (hh : 0 < h) (h0 : f 0 = 0)
    (h1 : f h = 0) :
    (π / h) ^ 4 * ∫ x in (0 : ℝ)..h, f x ^ 2 ≤ ∫ x in (0 : ℝ)..h, deriv (deriv f) x ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le one_le_two
  have hd : ContDiff ℝ 1 (deriv f) := by
    have : ContDiff ℝ (1 + 1) f := by rwa [one_add_one_eq_two]
    exact this.deriv'
  have c0 : Continuous f := hf.continuous
  have c1 : Continuous (deriv f) := hd.continuous
  have c2 : Continuous (deriv (deriv f)) := hd.continuous_deriv le_rfl
  set l := (π / h) ^ 2 with hl
  have hibp : ∫ x in (0 : ℝ)..h, f x * deriv (deriv f) x
      = -∫ x in (0 : ℝ)..h, deriv f x ^ 2 := by
    rw [integral_mul_deriv_eq_deriv_mul (u := f) (u' := deriv f) (v := deriv f)
      (v' := deriv (deriv f)) (fun x _ => (hf1.differentiable one_ne_zero x).hasDerivAt)
      (fun x _ => (hd.differentiable one_ne_zero x).hasDerivAt)
      (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), h0, h1]
    simp [pow_two]
  have w := wirtinger hf1 hh h0 h1
  rw [← hl] at w
  have i1 : IntervalIntegrable (fun x => deriv (deriv f) x ^ 2) volume 0 h :=
    (c2.pow 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => 2 * l * (f x * deriv (deriv f) x)) volume 0 h :=
    (continuous_const.mul (c0.mul c2)).intervalIntegrable _ _
  have i3 : IntervalIntegrable (fun x => l ^ 2 * f x ^ 2) volume 0 h :=
    (continuous_const.mul (c0.pow 2)).intervalIntegrable _ _
  have hsq : 0 ≤ ∫ x in (0 : ℝ)..h, (deriv (deriv f) x + l * f x) ^ 2 :=
    integral_nonneg hh.le fun _ _ => sq_nonneg _
  have e : (fun x => (deriv (deriv f) x + l * f x) ^ 2)
      = fun x => deriv (deriv f) x ^ 2 + 2 * l * (f x * deriv (deriv f) x) + l ^ 2 * f x ^ 2 := by
    funext x
    ring
  rw [e, intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp] at hsq
  have hl0 : 0 ≤ l := sq_nonneg _
  have h4 : (π / h) ^ 4 = l ^ 2 := by
    rw [hl]
    ring
  rw [h4]
  have := mul_le_mul_of_nonneg_left w hl0
  nlinarith

/-- A periodic function that vanishes at `0` is small near `0`: `v(x)² ≤ |x| ∫ v'²` for
`|x| ≤ L/2`. -/
theorem sq_le_abs_mul_integral_sq_deriv {v : ℝ → ℝ} {L : ℝ} (hv : ContDiff ℝ 1 v)
    (hp : Function.Periodic v L) (h0 : v 0 = 0) (hL : 0 < L) {x : ℝ} (hx : |x| ≤ L / 2) :
    v x ^ 2 ≤ |x| * ∫ y in (0 : ℝ)..L, deriv v y ^ 2 := by
  have dc : Continuous (deriv v) := hv.continuous_deriv le_rfl
  have c2 : Continuous fun y => deriv v y ^ 2 := dc.pow 2
  have per : Function.Periodic (fun y => deriv v y ^ 2) L := fun y => by
    have := periodic_of_hasDerivAt (fun y => (hv.differentiable one_ne_zero y).hasDerivAt) hp y
    simp only [this]
  have whole : ∫ y in (-(L / 2))..(L / 2), deriv v y ^ 2 = ∫ y in (0 : ℝ)..L, deriv v y ^ 2 := by
    have := per.intervalIntegral_add_eq (-(L / 2)) 0
    rwa [show -(L / 2) + L = L / 2 by ring, zero_add] at this
  have piece : ∀ a b : ℝ, a ≤ b → -(L / 2) ≤ a → b ≤ L / 2 →
      (v b - v a) ^ 2 ≤ (b - a) * ∫ y in (0 : ℝ)..L, deriv v y ^ 2 := by
    intro a b hab ha hb
    have ftc : ∫ y in a..b, deriv v y = v b - v a :=
      integral_eq_sub_of_hasDerivAt (fun y _ => (hv.differentiable one_ne_zero y).hasDerivAt)
        (dc.intervalIntegrable _ _)
    rw [← ftc, ← whole]
    refine (sq_intervalIntegral_le dc hab).trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab))
    exact integral_mono_interval ha hab hb (ae_of_all _ fun _ => sq_nonneg _)
      (c2.intervalIntegrable _ _)
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_total 0 x with h | h
  · have := piece 0 x h (by linarith) h2
    rw [h0, sub_zero, sub_zero] at this
    exact this.trans_eq (by rw [abs_of_nonneg h])
  · have := piece x 0 h h1 (by linarith)
    rw [h0, zero_sub, neg_sq, zero_sub] at this
    exact this.trans_eq (by rw [abs_of_nonpos h])

end PhysicsMath.Mathematics
