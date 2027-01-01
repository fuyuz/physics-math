module

public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.PSeries

/-!
# Gauss's hypergeometric equation and its solution near `u = 1`

`u (1-u) F'' + (c - (a+b+1) u) F' - a b F = 0`. For `c ∉ -ℕ` the solution that is regular at `0`
is the series `₂F₁(a, b; c; u)`. If `Re(a + b - c) > 0` and neither `a` nor `b` is in `-ℕ`, it is
not bounded as `u → 1⁻`; so a solution that is regular at both ends has `a` or `b` in `-ℕ`, and is
a polynomial. Pure analysis; no physical assumption is used.

## Main definitions
- `gaussCoeff a b c`, `gaussSeries a b c`: the coefficients and the sum, with `F(0) = 1`

## Main results
- `gaussSeries_equation`: the series solves the equation on `(-1, 1)`
- `hasDerivAt_gaussSeries`: `F' = (ab/c) F(a+1, b+1; c+1)`
- `recurrence_of_gauss_equation`: a solution that is analytic at `0` has
  `(c + k) F⁽ᵏ⁺¹⁾(0) = (a + k)(b + k) F⁽ᵏ⁾(0)`
- `tendsto_norm_gaussSeries_atTop`: unboundedness for `Re(a + b - c) > 0`
-/

@[expose] public section

open Filter Set Finset Complex
open scoped Topology

namespace PhysicsMath.Mathematics

variable {a b c : ℂ} {u : ℝ}

/-- The coefficients `(a)_k (b)_k / ((c)_k k!)`. -/
noncomputable def gaussCoeff (a b c : ℂ) : ℕ → ℂ
  | 0 => 1
  | k + 1 => (a + k) * (b + k) / ((c + k) * (k + 1)) * gaussCoeff a b c k

/-- The series `∑ (a)_k (b)_k / ((c)_k k!) u^k`. -/
noncomputable def gaussSeries (a b c : ℂ) (u : ℝ) : ℂ := ∑' k, gaussCoeff a b c k * (u : ℂ) ^ k

theorem gaussCoeff_succ_mul (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) :
    (k + 1) * (c + k) * gaussCoeff a b c (k + 1)
      = (a + k) * (b + k) * gaussCoeff a b c k := by
  have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
  have h2 := hc k
  rw [gaussCoeff]
  field_simp

theorem gaussCoeff_ne_zero (ha : ∀ k : ℕ, a + k ≠ 0) (hb : ∀ k : ℕ, b + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) : gaussCoeff a b c k ≠ 0 := by
  induction k with
  | zero => exact one_ne_zero
  | succ k ih =>
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (ha k) (hb k)) (mul_ne_zero (hc k) ?_)) ih
    exact_mod_cast k.succ_ne_zero

/-- If `a = -n` or `b = -n` the series stops: it is a polynomial. -/
theorem gaussCoeff_eq_zero {n : ℕ} (h : a = -n ∨ b = -n) {k : ℕ} (hk : n < k) :
    gaussCoeff a b c k = 0 := by
  induction k, hk using Nat.le_induction with
  | base => rcases h with h | h <;> simp [gaussCoeff, h]
  | succ k _ ih => rw [gaussCoeff, ih, mul_zero]

theorem gaussSeries_zero (a b c : ℂ) : gaussSeries a b c 0 = 1 := by
  rw [gaussSeries, tsum_eq_single 0 fun k hk => by simp [zero_pow hk]]
  simp [gaussCoeff]

private theorem tendsto_add_div_add (x y : ℂ) :
    Tendsto (fun k : ℕ => (x + k) / (y + k)) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => y + k) atTop (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono (f := fun k : ℕ => (k : ℝ) - ‖y‖) (fun k => ?_)
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
    have := norm_sub_norm_le (k : ℂ) (-y)
    rwa [norm_neg, sub_neg_eq_add, add_comm (k : ℂ), Complex.norm_natCast] at this
  have h2 := ((tendsto_inv₀_cobounded.comp h).const_mul (x - y)).const_add 1
  rw [mul_zero, add_zero] at h2
  refine h2.congr' ?_
  filter_upwards [h.eventually (Bornology.eventually_ne_cobounded 0)] with k hk
  rw [Function.comp_apply]
  field_simp
  ring

/-- The series converges absolutely for `|u| < 1`. -/
theorem summable_norm_gaussCoeff (a b c : ℂ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Summable fun k => ‖gaussCoeff a b c k‖ * r ^ k := by
  obtain ⟨ρ, hrρ, hρ1⟩ := exists_between h1
  have ht : Tendsto (fun k : ℕ => ‖(a + k) / (c + k) * ((b + k) / (1 + k))‖ * r) atTop (𝓝 r) := by
    have := (((tendsto_add_div_add a c).mul (tendsto_add_div_add b 1)).norm).mul_const r
    simpa using this
  refine summable_of_ratio_norm_eventually_le hρ1 ?_
  filter_upwards [ht.eventually_le_const hrρ] with k hk
  have e : ‖gaussCoeff a b c (k + 1)‖ * r ^ (k + 1)
      = (‖(a + k) / (c + k) * ((b + k) / (1 + k))‖ * r) * (‖gaussCoeff a b c k‖ * r ^ k) := by
    rw [gaussCoeff, norm_mul, div_mul_div_comm, add_comm (1 : ℂ) k, pow_succ]
    ring
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _)),
    Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _)), e]
  exact mul_le_mul_of_nonneg_right hk (mul_nonneg (norm_nonneg _) (pow_nonneg h0 _))

private theorem hasSum_gaussSeries (a b c : ℂ) (hu : |u| < 1) :
    HasSum (fun k => gaussCoeff a b c k * (u : ℂ) ^ k) (gaussSeries a b c u) := by
  refine (Summable.of_norm ?_).hasSum
  simpa [norm_mul, norm_pow] using summable_norm_gaussCoeff a b c (abs_nonneg u) hu

private theorem gaussCoeff_shift (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) :
    (k + 1) * gaussCoeff a b c (k + 1) = a * b / c * gaussCoeff (a + 1) (b + 1) (c + 1) k := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1 : ∀ k : ℕ, c + 1 + k ≠ 0 := fun k => by
    have := hc (k + 1)
    rwa [Nat.cast_add_one, add_comm (k : ℂ), ← add_assoc] at this
  induction k with
  | zero => simp [gaussCoeff]
  | succ k ih =>
    have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have h2 : ((k : ℂ) + 1 + 1) ≠ 0 := by exact_mod_cast (k + 1).succ_ne_zero
    have h3 := hc1 k
    have h4 : c + (k + 1) ≠ 0 := by rwa [add_comm (k : ℂ), ← add_assoc]
    have e : gaussCoeff (a + 1) (b + 1) (c + 1) (k + 1)
        = (a + 1 + k) * (b + 1 + k) / ((c + 1 + k) * (k + 1))
          * gaussCoeff (a + 1) (b + 1) (c + 1) k := by rw [gaussCoeff]
    have e' : gaussCoeff a b c (k + 1 + 1)
        = (a + (k + 1)) * (b + (k + 1)) / ((c + (k + 1)) * (k + 1 + 1))
          * gaussCoeff a b c (k + 1) := by
      rw [gaussCoeff]
      push_cast
      rfl
    have hg : a * b / c * gaussCoeff (a + 1) (b + 1) (c + 1) (k + 1)
        = (a + 1 + k) * (b + 1 + k) / ((c + 1 + k) * (k + 1))
          * ((k + 1) * gaussCoeff a b c (k + 1)) := by
      rw [e, ih]
      ring
    rw [Nat.cast_add_one, hg, e', show c + 1 + k = c + (k + 1) by ring]
    field_simp
    ring

/-- **The derivative** of the series is `(ab/c) ₂F₁(a+1, b+1; c+1; u)`. -/
theorem hasDerivAt_gaussSeries (hc : ∀ k : ℕ, c + k ≠ 0) (hu : |u| < 1) :
    HasDerivAt (gaussSeries a b c) (a * b / c * gaussSeries (a + 1) (b + 1) (c + 1) u) u := by
  obtain ⟨r, hur, hr1⟩ := exists_between hu
  have hr0 : 0 ≤ r := (abs_nonneg u).trans hur.le
  -- the derivatives of the terms
  have hs : Summable fun k : ℕ => ‖(k : ℂ) * gaussCoeff a b c k‖ * r ^ (k - 1) := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_norm_gaussCoeff (a + 1) (b + 1) (c + 1) hr0 hr1).mul_left
      ‖a * b / c‖).congr fun k => ?_
    rw [Nat.cast_add_one, gaussCoeff_shift hc, norm_mul, Nat.add_sub_cancel, mul_assoc]
  have key := hasDerivAt_tsum_of_isPreconnected (g := fun k (y : ℝ) => gaussCoeff a b c k * (y : ℂ) ^ k)
    (g' := fun k (y : ℝ) => (k : ℂ) * gaussCoeff a b c k * (y : ℂ) ^ (k - 1)) hs isOpen_Ioo
    (isPreconnected_Ioo (a := -r) (b := r)) (fun k y _ => ?_) (fun k y hy => ?_)
    (y₀ := u) (abs_lt.1 hur) (hasSum_gaussSeries a b c hu).summable (abs_lt.1 hur)
  · refine key.congr_deriv ?_
    have h0 : Summable fun k : ℕ => (k : ℂ) * gaussCoeff a b c k * (u : ℂ) ^ (k - 1) := by
      refine Summable.of_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_)
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hur.le _) (norm_nonneg _)
    rw [h0.tsum_eq_zero_add, Nat.cast_zero, zero_mul, zero_mul, zero_add, gaussSeries,
      ← tsum_mul_left]
    exact tsum_congr fun k => by
      rw [Nat.cast_add_one, gaussCoeff_shift hc, Nat.add_sub_cancel, mul_assoc]
  · refine ((((hasDerivAt_id y).ofReal_comp).fun_pow k).const_mul
      (gaussCoeff a b c k)).congr_deriv ?_
    simp only [id_eq, ofReal_one, mul_one]
    ring
  · rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_lt.2 hy).le _)
      (norm_nonneg _)

private theorem shift_ne {x : ℂ} (hx : ∀ k : ℕ, x + k ≠ 0) (m k : ℕ) : x + m + k ≠ 0 := by
  have := hx (m + k)
  rwa [Nat.cast_add, ← add_assoc] at this

/-- The `m`-th derivative of the series is a multiple of the series with shifted parameters. -/
theorem iteratedDeriv_gaussSeries (hc : ∀ k : ℕ, c + k ≠ 0) (m : ℕ) :
    ∀ u : ℝ, |u| < 1 → iteratedDeriv m (gaussSeries a b c) u
      = (∏ j ∈ range m, (a + j) * (b + j) / (c + j)) * gaussSeries (a + m) (b + m) (c + m) u := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro u hu
    have e : iteratedDeriv m (gaussSeries a b c) =ᶠ[𝓝 u] fun u =>
        (∏ j ∈ range m, (a + j) * (b + j) / (c + j))
          * gaussSeries (a + m) (b + m) (c + m) u := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
      exact ih v hv
    rw [iteratedDeriv_succ, e.deriv_eq,
      ((hasDerivAt_gaussSeries (shift_ne hc m) hu).const_mul _).deriv, prod_range_succ,
      Nat.cast_add_one, ← add_assoc, ← add_assoc, ← add_assoc, mul_assoc]

/-! ### The differential equation -/

/-- **The series solves Gauss's equation** on `(-1, 1)`. -/
theorem gaussSeries_equation (hc : ∀ k : ℕ, c + k ≠ 0) (hu : |u| < 1) :
    (u * (1 - u) : ℂ) * deriv (deriv (gaussSeries a b c)) u
      + (c - (a + b + 1) * u) * deriv (gaussSeries a b c) u
      - a * b * gaussSeries a b c u = 0 := by
  set f := gaussCoeff a b c with hf
  set S := gaussSeries a b c u with hS
  set S1 := deriv (gaussSeries a b c) u with hS1
  set S2 := deriv (deriv (gaussSeries a b c)) u with hS2
  have near : ∀ᶠ v : ℝ in 𝓝 u, |v| < 1 :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds hu
  have hc1 : ∀ k : ℕ, c + 1 + k ≠ 0 := fun k => by simpa using shift_ne hc 1 k
  have h0 : HasSum (fun k => f k * (u : ℂ) ^ k) S := hasSum_gaussSeries a b c hu
  have h1 : HasSum (fun k : ℕ => ((k : ℂ) + 1) * f (k + 1) * (u : ℂ) ^ k) S1 := by
    have e : S1 = a * b / c * gaussSeries (a + 1) (b + 1) (c + 1) u :=
      (hasDerivAt_gaussSeries hc hu).deriv
    rw [e]
    refine ((hasSum_gaussSeries _ _ _ hu).mul_left (a * b / c)).congr_fun fun k => ?_
    rw [hf, gaussCoeff_shift hc, mul_assoc]
  have h2 : HasSum (fun k : ℕ => ((k : ℂ) + 2) * ((k : ℂ) + 1) * f (k + 2) * (u : ℂ) ^ k) S2 := by
    have e : S2 = a * b / c * ((a + 1) * (b + 1) / (c + 1)
        * gaussSeries (a + 1 + 1) (b + 1 + 1) (c + 1 + 1) u) := by
      have : deriv (gaussSeries a b c) =ᶠ[𝓝 u] fun v =>
          a * b / c * gaussSeries (a + 1) (b + 1) (c + 1) v := by
        filter_upwards [near] with v hv
        exact (hasDerivAt_gaussSeries hc hv).deriv
      rw [hS2, this.deriv_eq]
      exact ((hasDerivAt_gaussSeries hc1 hu).const_mul _).deriv
    rw [e]
    refine (((hasSum_gaussSeries _ _ _ hu).mul_left _).mul_left (a * b / c)).congr_fun fun k => ?_
    have s1 : ((k : ℂ) + 2) * f (k + 2) = a * b / c * gaussCoeff (a + 1) (b + 1) (c + 1) (k + 1) := by
      have := gaussCoeff_shift (a := a) (b := b) hc (k + 1)
      rwa [Nat.cast_add_one, add_assoc, one_add_one_eq_two] at this
    have s2 := gaussCoeff_shift (a := a + 1) (b := b + 1) hc1 k
    calc ((k : ℂ) + 2) * ((k : ℂ) + 1) * f (k + 2) * (u : ℂ) ^ k
        = ((k : ℂ) + 1) * (((k : ℂ) + 2) * f (k + 2)) * (u : ℂ) ^ k := by ring
      _ = a * b / c * (((k : ℂ) + 1) * gaussCoeff (a + 1) (b + 1) (c + 1) (k + 1))
          * (u : ℂ) ^ k := by rw [s1]; ring
      _ = _ := by rw [s2]; ring
  -- `u S'`, `u S''` and `u² S''`
  have shift : ∀ (g : ℕ → ℂ) (m : ℕ) (s : ℂ), HasSum (fun k => g (k + m) * (u : ℂ) ^ k) s →
      (∀ i < m, g i = 0) → HasSum (fun k => g k * (u : ℂ) ^ k) ((u : ℂ) ^ m * s) := by
    intro g m s h hg
    have h' : HasSum (fun k => g (k + m) * (u : ℂ) ^ (k + m)) ((u : ℂ) ^ m * s) :=
      (h.mul_left ((u : ℂ) ^ m)).congr_fun fun k => by rw [pow_add]; ring
    rw [hasSum_nat_add_iff (f := fun k => g k * (u : ℂ) ^ k) m,
      sum_eq_zero fun i hi => by rw [hg i (mem_range.1 hi), zero_mul], add_zero] at h'
    exact h'
  have u1 : HasSum (fun k : ℕ => (k : ℂ) * f k * (u : ℂ) ^ k) (u * S1) := by
    have := shift (fun k => (k : ℂ) * f k) 1 S1 (h1.congr_fun fun k => by push_cast; ring)
      (fun i hi => by simp [Nat.lt_one_iff.1 hi])
    rwa [pow_one] at this
  have u2 : HasSum (fun k : ℕ => ((k : ℂ) + 1) * k * f (k + 1) * (u : ℂ) ^ k) (u * S2) := by
    have := shift (fun k => ((k : ℂ) + 1) * k * f (k + 1)) 1 S2
      (h2.congr_fun fun k => by push_cast; ring) (fun i hi => by simp [Nat.lt_one_iff.1 hi])
    rwa [pow_one] at this
  have u3 : HasSum (fun k : ℕ => (k : ℂ) * ((k : ℂ) - 1) * f k * (u : ℂ) ^ k) (u ^ 2 * S2) :=
    shift (fun k => (k : ℂ) * ((k : ℂ) - 1) * f k) 2 S2
      (h2.congr_fun fun k => by push_cast; ring) (fun i hi => by
        interval_cases i <;> simp)
  have left := u2.add (h1.mul_left c)
  have right := (u3.add (u1.mul_left (a + b + 1))).add (h0.mul_left (a * b))
  have := left.unique (right.congr_fun fun k => by
    linear_combination ((u : ℂ) ^ k) * gaussCoeff_succ_mul (a := a) (b := b) hc k)
  linear_combination this

/-! ### Solutions that are analytic at `0` -/

/-- **The recurrence of a regular solution**: if `F` is analytic at `0` and solves Gauss's equation
just to the right of `0`, then `(c+k) F⁽ᵏ⁺¹⁾(0) = (a+k)(b+k) F⁽ᵏ⁾(0)`. -/
theorem recurrence_of_gauss_equation {F : ℝ → ℂ} (hF : AnalyticAt ℝ F 0)
    (heq : ∀ᶠ u : ℝ in 𝓝[>] 0, (u * (1 - u) : ℂ) * deriv (deriv F) u
      + (c - (a + b + 1) * u) * deriv F u - a * b * F u = 0) (k : ℕ) :
    (c + k) * iteratedDeriv (k + 1) F 0 = (a + k) * (b + k) * iteratedDeriv k F 0 := by
  obtain ⟨ε, hε, han⟩ : ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (-ε) ε, AnalyticAt ℝ F u := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.1 hF.eventually_analyticAt
    exact ⟨ε, hε, fun u hu => h u (by rwa [mem_ball_zero_iff, Real.norm_eq_abs, abs_lt])⟩
  obtain ⟨δ, hδ, hδε, hode⟩ : ∃ δ > (0 : ℝ), δ ≤ ε ∧ ∀ u ∈ Ioo 0 δ,
      (u * (1 - u) : ℂ) * deriv (deriv F) u
        + (c - (a + b + 1) * u) * deriv F u - a * b * F u = 0 := by
    obtain ⟨δ, hδ, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 heq
    exact ⟨min δ ε, lt_min hδ hε, min_le_right _ _,
      fun u hu => h ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩⟩
  have hd : ∀ (n : ℕ) (u : ℝ), u ∈ Ioo (-ε) ε →
      HasDerivAt (iteratedDeriv n F) (iteratedDeriv (n + 1) F u) u := by
    intro n u hu
    have h := (han u hu).iterated_deriv n
    rw [← iteratedDeriv_eq_iterate] at h
    rw [iteratedDeriv_succ]
    exact h.differentiableAt.hasDerivAt
  have sub : Ioo 0 δ ⊆ Ioo (-ε) ε := fun u hu =>
    ⟨(neg_neg_of_pos hε).trans hu.1, hu.2.trans_le hδε⟩
  have all : ∀ n : ℕ, ∀ u ∈ Ioo 0 δ, (u * (1 - u) : ℂ) * iteratedDeriv (n + 2) F u
      + (c + n - (a + b + 1 + 2 * n) * u) * iteratedDeriv (n + 1) F u
      - (a + n) * (b + n) * iteratedDeriv n F u = 0 := by
    intro n
    induction n with
    | zero =>
      intro u hu
      simpa [iteratedDeriv_succ] using hode u hu
    | succ n ih =>
      intro u hu
      have hu' := sub hu
      have hid : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 u := by
        simpa using (hasDerivAt_id u).ofReal_comp
      have D := (((hid.mul (hid.const_sub 1)).mul (hd (n + 2) u hu')).add
        (((hid.const_mul (a + b + 1 + 2 * n)).const_sub (c + n)).mul (hd (n + 1) u hu'))).sub
        ((hd n u hu').const_mul ((a + n) * (b + n)))
      have z := D.unique ((hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with v hv
        exact ih v hv))
      simp only [Pi.mul_apply] at z
      push_cast
      linear_combination z
  have lim : ∀ n : ℕ, Tendsto (iteratedDeriv n F) (𝓝[>] 0) (𝓝 (iteratedDeriv n F 0)) := fun n =>
    (hd n 0 ⟨neg_neg_of_pos hε, hε⟩).continuousAt.continuousWithinAt
  have hid : Tendsto (fun v : ℝ => (v : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
  have T := (((hid.mul (hid.const_sub 1)).mul (lim (k + 2))).add
    (((hid.const_mul (a + b + 1 + 2 * k)).const_sub (c + k)).mul (lim (k + 1)))).sub
    ((lim k).const_mul ((a + k) * (b + k)))
  have z := tendsto_nhds_unique T (tendsto_const_nhds.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hδ] with v hv
    exact (all k v hv).symm))
  linear_combination z

/-! ### The behaviour at `u = 1` -/

/-- A sequence with `p (k+1) = (1 + ε k) p k`, `∑ |ε k| < ∞`, has a limit, which is not zero. -/
private theorem exists_tendsto_of_ratio {p ε : ℕ → ℂ} (hp : ∀ k, p (k + 1) = (1 + ε k) * p k)
    (h0 : p 0 ≠ 0) (hε : ∀ k, 1 + ε k ≠ 0) (hs : Summable fun k => ‖ε k‖) :
    ∃ K, K ≠ 0 ∧ Tendsto p atTop (𝓝 K) := by
  refine ⟨(∏' k, (1 + ε k)) * p 0, mul_ne_zero (tprod_one_add_ne_zero_of_summable hε hs) h0, ?_⟩
  have e : ∀ n, p n = (∏ k ∈ range n, (1 + ε k)) * p 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [hp, ih, prod_range_succ]; ring
  exact ((multipliable_one_add_of_summable hs).hasProd.tendsto_prod_nat.mul_const (p 0)).congr
    fun n => (e n).symm

private theorem summable_const_div {x : ℂ} {y : ℂ} (C : ℂ) :
    Summable fun k : ℕ => ‖C / ((x + k) * (y + k))‖ := by
  have h : ∀ z : ℂ, ∀ᶠ k : ℕ in atTop, (k : ℝ) / 2 ≤ ‖z + k‖ := by
    intro z
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ‖z‖)] with k hk
    have := norm_sub_norm_le (k : ℂ) (-z)
    rw [norm_neg, sub_neg_eq_add, add_comm (k : ℂ), Complex.norm_natCast] at this
    linarith
  have hs : Summable fun k : ℕ => 4 * ‖C‖ * (1 / (k : ℝ) ^ 2) :=
    (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left _
  refine Summable.of_norm_bounded_eventually_nat hs ?_
  filter_upwards [h x, h y, eventually_gt_atTop 0] with k h1 h2 hk
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  rw [norm_norm, norm_div, norm_mul]
  have := mul_le_mul h1 h2 (by positivity) (norm_nonneg _)
  refine (div_le_div_of_nonneg_left (norm_nonneg C) (by positivity) this).trans_eq ?_
  field_simp
  ring

/-- `∑ (w)_k/k! u^k = (1-u)^{-w}`. -/
private theorem gaussSeries_binomial (w : ℂ) (hu : |u| < 1) :
    gaussSeries w 1 1 u = exp (-w * Real.log (1 - u)) := by
  have hc : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k => by
    rw [add_comm]
    exact_mod_cast k.succ_ne_zero
  have near : ∀ v ∈ Ioo (-1 : ℝ) 1, HasDerivAt
      (fun v => gaussSeries w 1 1 v * exp (w * Real.log (1 - v))) 0 v := by
    intro v hv
    have hv' : |v| < 1 := abs_lt.2 hv
    have h1 : 1 - v ≠ 0 := (sub_pos.2 hv.2).ne'
    have hlog : HasDerivAt (fun v => w * (Real.log (1 - v) : ℂ)) (w * (-(1 - v)⁻¹ : ℝ)) v := by
      refine ((((hasDerivAt_id v).const_sub 1).log h1).congr_deriv ?_).ofReal_comp.const_mul w
      rw [id_eq, neg_div, one_div]
    refine ((hasDerivAt_gaussSeries hc hv').mul hlog.cexp).congr_deriv ?_
    -- `(1 - v) F' = w F`
    have key : (1 - v : ℂ) * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)
        = w * gaussSeries w 1 1 v := by
      have h := gaussSeries_equation (a := w) (b := 1) (c := 1) hc hv'
      -- the first order relation, term by term
      have s0 : HasSum (fun k => gaussCoeff w 1 1 k * (v : ℂ) ^ k) (gaussSeries w 1 1 v) :=
        hasSum_gaussSeries _ _ _ hv'
      have s1 : HasSum (fun k : ℕ => ((k : ℂ) + 1) * gaussCoeff w 1 1 (k + 1) * (v : ℂ) ^ k)
          (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v) := by
        refine ((hasSum_gaussSeries _ _ _ hv').mul_left _).congr_fun fun k => ?_
        rw [gaussCoeff_shift hc, mul_assoc]
      have s2 : HasSum (fun k : ℕ => (k : ℂ) * gaussCoeff w 1 1 k * (v : ℂ) ^ k)
          (v * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)) := by
        have h' : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * gaussCoeff w 1 1 (k + 1)
              * (v : ℂ) ^ (k + 1))
            (v * (w * 1 / 1 * gaussSeries (w + 1) (1 + 1) (1 + 1) v)) :=
          (s1.mul_left (v : ℂ)).congr_fun fun k => by push_cast; ring
        rw [hasSum_nat_add_iff (f := fun k : ℕ => (k : ℂ) * gaussCoeff w 1 1 k * (v : ℂ) ^ k) 1]
          at h'
        simpa using h'
      have := s1.unique (((s2.add (s0.mul_left w))).congr_fun fun k => by
        have e := gaussCoeff_succ_mul (a := w) (b := 1) hc k
        have h1k : (1 : ℂ) + k ≠ 0 := hc k
        have e' : ((k : ℂ) + 1) * gaussCoeff w 1 1 (k + 1) = (w + k) * gaussCoeff w 1 1 k := by
          refine mul_left_cancel₀ h1k ?_
          linear_combination e
        rw [e']
        ring)
      linear_combination this
    have hv1 : (1 - v : ℂ) ≠ 0 := by exact_mod_cast h1
    push_cast
    field_simp
    linear_combination cexp (w * Real.log (1 - v)) * key
  have const := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun v hv => (near v hv).differentiableAt.differentiableWithinAt) (fun v hv => (near v hv).deriv)
    (x := u) (y := 0) (abs_lt.1 hu) ⟨neg_one_lt_zero, one_pos⟩
  rw [gaussSeries_zero, sub_zero, Real.log_one, ofReal_zero, mul_zero, exp_zero, mul_one] at const
  rw [neg_mul, exp_neg]
  exact eq_inv_of_mul_eq_one_left const

/-- **Not bounded at `u = 1`**: if `Re(a+b-c) > 0` and none of `a`, `b`, `c`, `a+b-c` is in `-ℕ`,
the series grows without bound. -/
theorem tendsto_norm_gaussSeries_atTop (ha : ∀ k : ℕ, a + k ≠ 0) (hb : ∀ k : ℕ, b + k ≠ 0)
    (hc : ∀ k : ℕ, c + k ≠ 0) (hw : 0 < (a + b - c).re) :
    Tendsto (fun u => ‖gaussSeries a b c u‖) (𝓝[<] 1) atTop := by
  set w := a + b - c with hw'
  set σ : ℝ := w.re with hσ
  have hw0 : ∀ k : ℕ, w + k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [add_re, natCast_re, zero_re, ← hσ] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hσ0 : ∀ k : ℕ, (σ : ℂ) + k ≠ 0 := fun k h => by
    have := congrArg re h
    rw [add_re, natCast_re, ofReal_re, zero_re] at this
    linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have h1c : ∀ k : ℕ, (1 : ℂ) + k ≠ 0 := fun k => by
    rw [add_comm]
    exact_mod_cast k.succ_ne_zero
  have e0 := gaussCoeff_ne_zero hw0 h1c h1c
  have e1 := gaussCoeff_ne_zero hσ0 h1c h1c
  have step : ∀ (x : ℂ) (k : ℕ), gaussCoeff x 1 1 (k + 1)
      = (x + k) / (k + 1) * gaussCoeff x 1 1 k := fun x k => by
    have h1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
    rw [gaussCoeff, add_comm (1 : ℂ) k]
    field_simp
  -- `d = f / e` has a limit `K ≠ 0`
  obtain ⟨K, hK, hd⟩ : ∃ K, K ≠ 0
      ∧ Tendsto (fun k => gaussCoeff a b c k / gaussCoeff w 1 1 k) atTop (𝓝 K) := by
    have eps : ∀ k : ℕ, 1 + (a * b - c * w) / ((c + k) * (w + k))
        = (a + k) * (b + k) / ((c + k) * (w + k)) := fun k => by
      have h1 := hc k
      have h2 := hw0 k
      field_simp
      rw [hw']
      ring
    refine exists_tendsto_of_ratio (ε := fun k => (a * b - c * w) / ((c + k) * (w + k)))
      (fun k => ?_) (by simp [gaussCoeff]) (fun k => ?_) (summable_const_div _)
    · have h1 := hc k
      have h2 := hw0 k
      have h3 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast k.succ_ne_zero
      have h4 := e0 k
      rw [eps, step, gaussCoeff]
      field_simp
    · rw [eps]
      exact div_ne_zero (mul_ne_zero (ha k) (hb k)) (mul_ne_zero (hc k) (hw0 k))
  -- `|e| / e_σ` is bounded
  obtain ⟨C, hC0, hC⟩ : ∃ C, 0 < C ∧ ∀ k, ‖gaussCoeff w 1 1 k‖ ≤ C * ‖gaussCoeff σ 1 1 k‖ := by
    set q : ℕ → ℂ := fun k => ((‖gaussCoeff w 1 1 k‖ / ‖gaussCoeff σ 1 1 k‖ : ℝ) : ℂ) with hq
    set δ : ℕ → ℝ := fun k => ‖w + k‖ / (σ + k) - 1 with hδ
    have hσk : ∀ k : ℕ, 0 < σ + k := fun k => by
      linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
    have hnorm : ∀ k : ℕ, σ + k ≤ ‖w + k‖ := fun k => by
      have := re_le_norm (w + k)
      rwa [add_re, natCast_re] at this
    have hδ0 : ∀ k, 0 ≤ δ k := fun k => by
      rw [hδ]
      exact sub_nonneg.2 ((one_le_div (hσk k)).2 (hnorm k))
    have hδ1 : ∀ k, δ k ≤ ‖((w.im : ℂ) ^ 2) / (((σ : ℂ) + k) * ((σ : ℂ) + k))‖ := by
      intro k
      have hsq : ‖w + k‖ ^ 2 = (σ + k) ^ 2 + w.im ^ 2 := by
        rw [Complex.sq_norm, normSq_apply, add_re, add_im, natCast_re, natCast_im, add_zero, hσ]
        ring
      have e : ‖((w.im : ℂ) ^ 2) / (((σ : ℂ) + k) * ((σ : ℂ) + k))‖ = w.im ^ 2 / (σ + k) ^ 2 := by
        have : ((σ : ℂ) + k) = ((σ + k : ℝ) : ℂ) := by push_cast; rfl
        rw [this, norm_div, norm_mul, norm_pow, norm_real, norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, sq_abs, abs_of_pos (hσk k), ← pow_two]
      rw [e]
      change ‖w + k‖ / (σ + k) - 1 ≤ _
      have h1 := hσk k
      have h2 := hnorm k
      have h3 : ‖w + k‖ / (σ + k) - 1 = (‖w + k‖ - (σ + k)) / (σ + k) := by
        field_simp
      have h4 : (‖w + k‖ - (σ + k)) * (σ + k) ≤ w.im ^ 2 := by
        have := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (σ + k)))
          (sub_nonneg.2 h2)
        have h5 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (a := σ + k) (norm_nonneg
          (w + k))) (sub_nonneg.2 h2)
        linear_combination h5 + hsq
      rw [h3, div_le_div_iff₀ h1 (pow_pos h1 2), pow_two (σ + k), ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h4 h1.le
    obtain ⟨L, -, hL⟩ : ∃ L, L ≠ 0 ∧ Tendsto q atTop (𝓝 L) := by
      refine exists_tendsto_of_ratio (ε := fun k => (δ k : ℂ)) (fun k => ?_) ?_ (fun k => ?_)
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (summable_const_div (x := (σ : ℂ)) (y := σ) ((w.im : ℂ) ^ 2)))
      · have h1 : (1 : ℂ) + (δ k : ℂ) = ((‖w + k‖ / (σ + k) : ℝ) : ℂ) := by
          rw [hδ]
          push_cast
          ring
        rw [h1, hq]
        dsimp only
        rw [← ofReal_mul, step, step, norm_mul, norm_mul, norm_div, norm_div]
        congr 1
        have h2 : ‖(σ : ℂ) + k‖ = σ + k := by
          rw [show ((σ : ℂ) + k) = ((σ + k : ℝ) : ℂ) by push_cast; rfl, norm_real,
            Real.norm_of_nonneg (hσk k).le]
        have h3 : ‖(k : ℂ) + 1‖ ≠ 0 := norm_ne_zero_iff.2 (by exact_mod_cast k.succ_ne_zero)
        have h4 := norm_ne_zero_iff.2 (e1 k)
        have h5 := (hσk k).ne'
        rw [h2]
        field_simp
      · simp [hq, gaussCoeff]
      · exact_mod_cast (show (1 : ℝ) + δ k ≠ 0 by linarith [hδ0 k])
      · rw [norm_real, Real.norm_of_nonneg (hδ0 k)]
        exact hδ1 k
    obtain ⟨C, hC⟩ := hL.norm.bddAbove_range
    refine ⟨max C 1, lt_max_of_lt_right one_pos, fun k => ?_⟩
    have h := (hC ⟨k, rfl⟩).trans (le_max_left C 1)
    rw [hq] at h
    dsimp only at h
    rw [norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)),
      div_le_iff₀ (norm_pos_iff.2 (e1 k))] at h
    exact h
  -- `e_σ` is positive
  have pos : ∀ k, ‖gaussCoeff σ 1 1 k‖ = (gaussCoeff σ 1 1 k).re
      ∧ gaussCoeff σ 1 1 k = ((gaussCoeff σ 1 1 k).re : ℂ) := by
    have h : ∀ k, ∃ r : ℝ, 0 ≤ r ∧ gaussCoeff σ 1 1 k = r := by
      intro k
      induction k with
      | zero => exact ⟨1, zero_le_one, by simp [gaussCoeff]⟩
      | succ k ih =>
        obtain ⟨r, hr, e⟩ := ih
        refine ⟨(σ + k) / (k + 1) * r, mul_nonneg (div_nonneg ?_ (by positivity)) hr, ?_⟩
        · linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
        · rw [step, e]
          push_cast
          ring
    intro k
    obtain ⟨r, hr, e⟩ := h k
    rw [e, norm_real, Real.norm_of_nonneg hr, ofReal_re]
    exact ⟨rfl, rfl⟩
  -- the main term and the rest
  have hK2 : 0 < ‖K‖ / 2 := half_pos (norm_pos_iff.2 hK)
  set η := ‖K‖ / 2 / C with hη
  have hη0 : 0 < η := div_pos hK2 hC0
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.1 hd) η hη0)
  set g : ℕ → ℂ := fun k => gaussCoeff a b c k - K * gaussCoeff w 1 1 k with hg
  set B := ∑ k ∈ range N, ‖g k‖ with hB
  have tail : ∀ k, N ≤ k → ‖g k‖ ≤ ‖K‖ / 2 * (gaussCoeff σ 1 1 k).re := by
    intro k hk
    have h := (hN k hk).le
    rw [dist_eq_norm] at h
    have e : g k = (gaussCoeff a b c k / gaussCoeff w 1 1 k - K) * gaussCoeff w 1 1 k := by
      rw [hg]
      dsimp only
      rw [sub_mul, div_mul_cancel₀ _ (e0 k)]
    rw [e, norm_mul, ← (pos k).1]
    refine (mul_le_mul h (hC k) (norm_nonneg _) hη0.le).trans_eq ?_
    rw [hη]
    field_simp
  have bound : ∀ u ∈ Ioo (0 : ℝ) 1,
      ‖K‖ / 2 * Real.exp (-σ * Real.log (1 - u)) - B ≤ ‖gaussSeries a b c u‖ := by
    intro u hu
    have hu' : |u| < 1 := abs_lt.2 ⟨by linarith [hu.1], hu.2⟩
    have sf := hasSum_gaussSeries a b c hu'
    have se := (hasSum_gaussSeries w 1 1 hu').mul_left K
    have sg : HasSum (fun k => g k * (u : ℂ) ^ k)
        (gaussSeries a b c u - K * gaussSeries w 1 1 u) :=
      (sf.sub se).congr_fun fun k => by
        rw [hg]
        ring
    have sσ : HasSum (fun k => (gaussCoeff σ 1 1 k).re * u ^ k)
        (Real.exp (-σ * Real.log (1 - u))) := by
      have h := hasSum_gaussSeries (σ : ℂ) 1 1 hu'
      rw [gaussSeries_binomial _ hu'] at h
      have e : exp (-(σ : ℂ) * Real.log (1 - u)) = (Real.exp (-σ * Real.log (1 - u)) : ℂ) := by
        push_cast
        rfl
      rw [e] at h
      refine hasSum_ofReal.1 (h.congr_fun fun k => ?_)
      rw [ofReal_mul, ofReal_pow, ← (pos k).2]
    have small : ‖gaussSeries a b c u - K * gaussSeries w 1 1 u‖
        ≤ B + ‖K‖ / 2 * Real.exp (-σ * Real.log (1 - u)) := by
      have hs : Summable fun k => (if k < N then ‖g k‖ else 0)
          + ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) :=
        (summable_of_ne_finset_zero (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk).add (sσ.summable.mul_left _)
      have le : ∀ k, ‖g k * (u : ℂ) ^ k‖ ≤ (if k < N then ‖g k‖ else 0)
          + ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) := by
        intro k
        have hre : 0 ≤ (gaussCoeff σ 1 1 k).re := (pos k).1 ▸ norm_nonneg _
        have huk : u ^ k ≤ 1 := pow_le_one₀ hu.1.le hu.2.le
        have h0 : 0 ≤ ‖K‖ / 2 * ((gaussCoeff σ 1 1 k).re * u ^ k) :=
          mul_nonneg hK2.le (mul_nonneg hre (pow_nonneg hu.1.le _))
        rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hu.1.le]
        split
        · exact le_add_of_le_of_nonneg (mul_le_of_le_one_right (norm_nonneg _) huk) h0
        · rw [zero_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (tail k (not_lt.1 ‹_›)) (pow_nonneg hu.1.le _)
      rw [← sg.tsum_eq]
      refine (tsum_of_norm_bounded hs.hasSum le).trans_eq ?_
      rw [Summable.tsum_add (summable_of_ne_finset_zero (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk) (sσ.summable.mul_left _), tsum_mul_left, sσ.tsum_eq,
        tsum_eq_sum (s := range N) fun k hk => by
          rw [Finset.mem_range] at hk
          exact ite_eq_right hk,
        sum_congr rfl fun k hk => ite_eq_left (Finset.mem_range.1 hk)]
    have main : ‖K * gaussSeries w 1 1 u‖ = ‖K‖ * Real.exp (-σ * Real.log (1 - u)) := by
      rw [gaussSeries_binomial _ hu', norm_mul, norm_exp]
      congr 2
      rw [neg_mul, neg_re, re_mul_ofReal, neg_mul]
    have tri := norm_sub_norm_le (K * gaussSeries w 1 1 u) (gaussSeries a b c u)
    rw [norm_sub_rev, main] at tri
    linarith
  -- `(1-u)^{-σ} → ∞`
  have hlim : Tendsto (fun u : ℝ => Real.exp (-σ * Real.log (1 - u))) (𝓝[<] 1) atTop := by
    have h1 : Tendsto (fun u : ℝ => 1 - u) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
          simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).const_sub 1
        exact h.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact sub_pos.2 hu
    have h2 := Real.tendsto_log_nhdsGT_zero.comp h1
    refine Real.tendsto_exp_atTop.comp ?_
    have := h2.const_mul_atBot_of_neg (neg_neg_of_pos hw)
    exact this
  refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-B)
    (hlim.const_mul_atTop hK2))
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
  rw [← sub_eq_add_neg]
  exact bound u hu

end PhysicsMath.Mathematics
