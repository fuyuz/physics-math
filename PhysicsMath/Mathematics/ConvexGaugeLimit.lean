module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import PhysicsMath.Mathematics.ConvexGauge
public import PhysicsMath.Mathematics.ParametricIntervalContinuity

/-!
# The periodic solution of a convex gauge for small `ε`

For the gauge `g` of a strictly convex curve around the origin and a small number `ε > 0` let `v` be
the positive periodic solution of `v' = 1 - K v` of `ConvexGauge.lean`. The function `v/g²` is
constant up to the factor `e^a` with `a = ε ∫ μ`, because `(v/g²)' ≥ -ε μ v/g²`. So

  `ε ∫ μ · ∫ v μ → ∫ 1/g² · ∫ (g² - g'²)` for `ε → 0`.

The limit is four times the product of the areas of the convex body that is bounded by the curve
and of its polar body. Pure mathematics; no physical assumption is used.

## Main results
- `IsGaugeSolution.le_exp_mul`: `v/g²` is constant up to the factor `e^a`
- `IsGaugeSolution.integral_mul_integral_le`, `IsGaugeSolution.le_integral_mul_integral`
- `IsConvexGauge.tendsto_integral_mul_integral`: **the limit for `ε → 0`**
-/

@[expose] public section

open Filter Function Real Set
open scoped Topology

namespace PhysicsMath.Mathematics

variable {g v : ℝ → ℝ} {ε : ℝ}

/-- `∫ g (g + g'') = ∫ (g² - g'²)`. -/
theorem IsConvexGauge.integral_mul_curvature (hg : IsConvexGauge g) :
    ∫ x in 0..2 * π, g x * (g x + deriv (deriv g) x)
      = ∫ x in 0..2 * π, (g x ^ 2 - deriv g x ^ 2) := by
  have c1 := hg.continuous
  have c2 := hg.continuous_deriv
  have c3 := hg.continuous_deriv_deriv
  rw [← sub_eq_zero, ← intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => g x * deriv g x)
      (fun x _ => ((hg.hasDerivAt x).fun_mul (hg.hasDerivAt_deriv x)).congr_deriv (by ring))
      (Continuous.intervalIntegrable (by fun_prop) _ _), hg.periodic.eq,
    (periodic_deriv hg.periodic).eq, sub_self]

/-- If `p/q` is constant on `[a, b]` up to the factor `C`, then `∫ 1/p · ∫ p m` is at most
`C ∫ 1/q · ∫ q m` for every weight `m ≥ 0`. -/
theorem integral_inv_mul_integral_le {p q m : ℝ → ℝ} {a b C : ℝ} (hab : a ≤ b)
    (hp : Continuous p) (hp0 : ∀ x, 0 < p x) (hq : Continuous q) (hq0 : ∀ x, 0 < q x)
    (hm : Continuous m) (hm0 : ∀ x, 0 ≤ m x)
    (h : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, p s * q t ≤ C * (q s * p t)) :
    (∫ x in a..b, (p x)⁻¹) * ∫ x in a..b, p x * m x
      ≤ C * ((∫ x in a..b, (q x)⁻¹) * ∫ x in a..b, q x * m x) := by
  have hpi : Continuous fun x => (p x)⁻¹ := hp.inv₀ fun x => (hp0 x).ne'
  have hqi : Continuous fun x => (q x)⁻¹ := hq.inv₀ fun x => (hq0 x).ne'
  rw [← intervalIntegral.integral_mul_const, ← mul_assoc, mul_right_comm,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun t ht => ?_
  rw [← intervalIntegral.integral_const_mul, mul_right_comm, mul_comm,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_mono_on hab (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
  have h1 := mul_le_mul_of_nonneg_right (h s hs t ht) (hm0 s)
  have e : p t * (q s * m s * (C * (q t)⁻¹)) = C * (q s * p t) * m s / q t := by ring
  rw [inv_mul_le_iff₀ (hp0 t), e, le_div_iff₀ (hq0 t)]
  linarith

namespace IsGaugeSolution

variable (hv : IsGaugeSolution g ε (2 * π) v) (hg : IsConvexGauge g) (hε0 : 0 ≤ ε)
  (hε : ∀ x, 0 < g x + ε * deriv g x)
include hv hg hε0 hε

/-- **The solution is close to a multiple of `g²`**: at two points of the circle the values of
`v/g²` differ at most by the factor `e^a`, `a = ε ∫ μ`. -/
theorem le_exp_mul {s t : ℝ} (hs : s ∈ Icc 0 (2 * π)) (ht : t ∈ Icc 0 (2 * π)) :
    v s / g s ^ 2 ≤ exp (ε * ∫ x in 0..2 * π, gaugeWeight g ε x) * (v t / g t ^ 2) := by
  have hm := hg.continuous_gaugeWeight hε
  have hm0 := hg.gaugeWeight_pos hε
  have hd : ∀ x, HasDerivAt
      (fun x => v x / g x ^ 2 * exp (ε * ∫ y in 0..x, gaugeWeight g ε y))
      ((g x ^ 2)⁻¹ * exp (ε * ∫ y in 0..x, gaugeWeight g ε y)) x := fun x => by
    have hx := (hg.pos x).ne'
    refine (((hv.hasDerivAt x).fun_div ((hg.hasDerivAt x).fun_pow 2) (pow_ne_zero 2 hx)).fun_mul
      (((hm.integral_hasStrictDerivAt 0 x).hasDerivAt).const_mul ε).exp).congr_deriv ?_
    rw [gaugeRate]
    push_cast
    field_simp
    ring
  have hmono := monotone_of_hasDerivAt_nonneg hd fun x => by
    have := hg.pos x
    positivity
  have hi : ∀ a b, IntervalIntegrable (gaugeWeight g ε) MeasureTheory.volume a b :=
    fun a b => hm.intervalIntegrable a b
  -- the comparison of two points in the order of the line
  have key : ∀ r, s ≤ r → ∫ x in s..r, gaugeWeight g ε x ≤ ∫ x in 0..2 * π, gaugeWeight g ε x →
      v s / g s ^ 2 ≤ exp (ε * ∫ x in 0..2 * π, gaugeWeight g ε x) * (v r / g r ^ 2) :=
    fun r hr hle => by
      have h1 := hmono hr
      have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s r)
      have h3 : 0 ≤ v r / g r ^ 2 := div_nonneg (hv.pos r).le (sq_nonneg _)
      simp only at h1
      rw [← h2, mul_add, exp_add, mul_left_comm, mul_comm (v s / g s ^ 2)] at h1
      have h4 := le_of_mul_le_mul_left h1 (exp_pos _)
      rw [mul_comm] at h4
      exact h4.trans (mul_le_mul_of_nonneg_right
        (exp_le_exp.2 (mul_le_mul_of_nonneg_left hle hε0)) h3)
  have hpos : ∀ a b, a ≤ b → 0 ≤ ∫ x in a..b, gaugeWeight g ε x := fun a b hab =>
    intervalIntegral.integral_nonneg hab fun x _ => (hm0 x).le
  rcases le_total s t with hst | hts
  · refine key t hst ?_
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 s) (hi s t)
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (2 * π))
    linarith [hpos 0 s hs.1, hpos t (2 * π) ht.2]
  · have h3 := key (t + 2 * π) (by linarith [hs.2, ht.1]) (by
      have h1 := intervalIntegral.integral_add_adjacent_intervals (hi t s) (hi s (t + 2 * π))
      have h2 := (periodic_gaugeWeight hg.periodic ε).intervalIntegral_add_eq t 0
      rw [zero_add] at h2
      linarith [hpos t s hts])
    rwa [hv.periodic, hg.periodic] at h3

/-- An upper bound for `∫ 1/v · ∫ v μ`. -/
theorem integral_mul_integral_le :
    (∫ x in 0..2 * π, (v x)⁻¹) * ∫ x in 0..2 * π, v x * gaugeWeight g ε x
      ≤ exp (ε * ∫ x in 0..2 * π, gaugeWeight g ε x)
        * ((∫ x in 0..2 * π, (g x ^ 2)⁻¹) * ∫ x in 0..2 * π, g x ^ 2 * gaugeWeight g ε x) :=
  integral_inv_mul_integral_le two_pi_pos.le hv.continuous hv.pos (hg.continuous.pow 2)
    (fun x => pow_pos (hg.pos x) 2) (hg.continuous_gaugeWeight hε)
    (fun x => (hg.gaugeWeight_pos hε x).le) fun s hs t ht => by
      have h := hv.le_exp_mul hg hε0 hε hs ht
      rwa [mul_div_assoc', div_le_div_iff₀ (pow_pos (hg.pos s) 2) (pow_pos (hg.pos t) 2),
        mul_assoc, mul_comm (v t)] at h

/-- A lower bound for `∫ 1/v · ∫ v μ`. -/
theorem le_integral_mul_integral :
    (∫ x in 0..2 * π, (g x ^ 2)⁻¹) * ∫ x in 0..2 * π, g x ^ 2 * gaugeWeight g ε x
      ≤ exp (ε * ∫ x in 0..2 * π, gaugeWeight g ε x)
        * ((∫ x in 0..2 * π, (v x)⁻¹) * ∫ x in 0..2 * π, v x * gaugeWeight g ε x) :=
  integral_inv_mul_integral_le two_pi_pos.le (hg.continuous.pow 2)
    (fun x => pow_pos (hg.pos x) 2) hv.continuous hv.pos (hg.continuous_gaugeWeight hε)
    (fun x => (hg.gaugeWeight_pos hε x).le) fun s hs t ht => by
      have h := hv.le_exp_mul hg hε0 hε ht hs
      rw [mul_div_assoc', div_le_div_iff₀ (pow_pos (hg.pos t) 2) (pow_pos (hg.pos s) 2)] at h
      linarith

end IsGaugeSolution

namespace IsConvexGauge

variable (hg : IsConvexGauge g)
include hg

private theorem continuousAt_integral {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousAt (fun ε => ∫ x in 0..2 * π, w x * gaugeWeight g ε x) 0 := by
  obtain ⟨r, hr, h⟩ := hg.exists_forall_add_pos
  have c1 := hg.continuous
  have c2 := hg.continuous_deriv
  have c3 := hg.continuous_deriv_deriv
  exact continuousAt_intervalIntegral_of_continuousOn_prod (c := -r) (d := r)
    (f := fun p => w p.2 * gaugeWeight g p.1 p.2) two_pi_pos.le ⟨neg_lt_zero.2 hr, hr⟩
    (ContinuousOn.mul (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp =>
      (h p.1 hp.1 p.2).ne'))

/-- `ε ∫ μ → 0` for `ε → 0`. -/
theorem tendsto_mul_integral_gaugeWeight :
    Tendsto (fun ε => ε * ∫ x in 0..2 * π, gaugeWeight g ε x) (𝓝 0) (𝓝 0) := by
  have h := (continuousAt_id (x := (0 : ℝ))).tendsto.mul
    (hg.continuousAt_integral (continuous_const (y := (1 : ℝ)))).tendsto
  simpa using h

/-- **The limit for `ε → 0`**: `ε ∫ μ · ∫ v μ → ∫ 1/g² · ∫ (g² - g'²)`. -/
theorem tendsto_integral_mul_integral {v : ℝ → ℝ → ℝ}
    (hv : ∀ᶠ ε in 𝓝[>] 0, IsGaugeSolution g ε (2 * π) (v ε)) :
    Tendsto (fun ε => (ε * ∫ x in 0..2 * π, gaugeWeight g ε x)
        * ∫ x in 0..2 * π, v ε x * gaugeWeight g ε x) (𝓝[>] 0)
      (𝓝 ((∫ x in 0..2 * π, (g x ^ 2)⁻¹) * ∫ x in 0..2 * π, (g x ^ 2 - deriv g x ^ 2))) := by
  have h1 := hg.tendsto_mul_integral_gaugeWeight.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 := ((hg.continuousAt_integral (w := fun x => g x ^ 2)
    (hg.continuous.pow 2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).const_mul
      (∫ x in 0..2 * π, (g x ^ 2)⁻¹)
  have e : ∀ x, g x ^ 2 * gaugeWeight g 0 x = g x * (g x + deriv (deriv g) x) := fun x => by
    have := (hg.pos x).ne'
    rw [gaugeWeight, zero_mul, add_zero]
    field_simp
  simp only [e] at h2
  rw [hg.integral_mul_curvature] at h2
  obtain ⟨r, hr, h⟩ := hg.exists_forall_add_pos
  have hgood : ∀ᶠ ε in 𝓝[>] 0, 0 < ε ∧ ∀ x, 0 < g x + ε * deriv g x := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact ⟨hε.1, h ε ⟨by linarith [hε.1], hε.2.le⟩⟩
  have h3 := (h1.neg.rexp.mul h2)
  have h4 := (h1.rexp.mul h2)
  rw [neg_zero, exp_zero, one_mul] at h3
  rw [exp_zero, one_mul] at h4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h3 h4 ?_ ?_
  · filter_upwards [hgood, hv] with ε hε hvε
    have h5 := hvε.le_integral_mul_integral hg hε.1.le hε.2
    rw [hvε.integral_inv hg hε.2 hg.periodic] at h5
    rwa [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
  · filter_upwards [hgood, hv] with ε hε hvε
    have h5 := hvε.integral_mul_integral_le hg hε.1.le hε.2
    rwa [hvε.integral_inv hg hε.2 hg.periodic] at h5

end IsConvexGauge

end PhysicsMath.Mathematics
