module

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Gauss's hypergeometric equation

`u (1-u) F'' + (c - (a+b+1) u) F' - a b F = 0`. For `c ∉ -ℕ` the solution that is regular at `0`
is the series `₂F₁(a, b; c; u)`. Its behaviour at `u = 1` is in `GaussEquationEndpoint.lean`.
Pure analysis; no physical assumption is used.

## Main definitions
- `gaussCoeff a b c`, `gaussSeries a b c`: the coefficients and the sum, with `F(0) = 1`

## Main results
- `gaussSeries_eq_ordinaryHypergeometric`: this is `₂F₁` of Mathlib
- `gaussSeries_equation`: the series solves the equation on `(-1, 1)`
- `hasDerivAt_gaussSeries`: `F' = (ab/c) F(a+1, b+1; c+1)`
- `recurrence_of_gauss_equation`: a solution that is analytic at `0` has
  `(c + k) F⁽ᵏ⁺¹⁾(0) = (a + k)(b + k) F⁽ᵏ⁾(0)`
- `eventuallyEq_gaussSeries_of_equation`: such a solution is `F(0) ₂F₁`
- `eq_zero_of_gauss_equation_of_neg_nat`: at `c ∈ -ℕ` such a solution vanishes at `0`
- `gaussSeries_one_ne_zero`: a symmetric polynomial solution does not vanish at `u = 1`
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

/-- `gaussSeries` is Mathlib's `ordinaryHypergeometric` at a real argument. -/
theorem gaussSeries_eq_ordinaryHypergeometric (a b c : ℂ) (u : ℝ) :
    gaussSeries a b c u = ordinaryHypergeometric a b c (u : ℂ) := by
  have h : ∀ k, gaussCoeff a b c k = ordinaryHypergeometricCoefficient a b c k := by
    intro k
    induction k with
    | zero => simp [gaussCoeff, ordinaryHypergeometricCoefficient]
    | succ k ih =>
      simp only [gaussCoeff, ih, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, mul_inv, div_eq_mul_inv]
      ring
  rw [ordinaryHypergeometric_eq_tsum]
  exact tsum_congr fun k => by rw [h, smul_eq_mul]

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

/-- The series converges to its sum for `|u| < 1`. -/
theorem hasSum_gaussSeries (a b c : ℂ) (hu : |u| < 1) :
    HasSum (fun k => gaussCoeff a b c k * (u : ℂ) ^ k) (gaussSeries a b c u) := by
  refine (Summable.of_norm ?_).hasSum
  simpa [norm_mul, norm_pow] using summable_norm_gaussCoeff a b c (abs_nonneg u) hu

/-- `(k+1)` times a coefficient is `ab/c` times the coefficient with shifted parameters. -/
theorem gaussCoeff_shift (hc : ∀ k : ℕ, c + k ≠ 0) (k : ℕ) :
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
  have key := hasDerivAt_tsum_of_isPreconnected
    (g := fun k (y : ℝ) => gaussCoeff a b c k * (y : ℂ) ^ k)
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
    have s1 : ((k : ℂ) + 2) * f (k + 2)
        = a * b / c * gaussCoeff (a + 1) (b + 1) (c + 1) (k + 1) := by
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

/-- The series is analytic on `(-1, 1)`. -/
theorem analyticAt_gaussSeries (a b c : ℂ) (hu : |u| < 1) :
    AnalyticAt ℝ (gaussSeries a b c) u := by
  set p := FormalMultilinearSeries.ofScalars ℂ (gaussCoeff a b c) with hp
  obtain ⟨r, hur, hr1⟩ := exists_between hu
  have hr0 : 0 ≤ r := (abs_nonneg u).trans hur.le
  have hr : (r.toNNReal : ENNReal) ≤ p.radius := by
    refine p.le_radius_of_summable_norm ?_
    refine (summable_norm_gaussCoeff a b c hr0 hr1).congr fun n => ?_
    rw [hp, FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal r hr0]
  have hr0' : 0 < p.radius :=
    lt_of_lt_of_le (ENNReal.coe_pos.2 (Real.toNNReal_pos.2 ((abs_nonneg u).trans_lt hur))) hr
  have h1 : AnalyticAt ℂ p.sum (u : ℂ) := by
    refine (p.hasFPowerSeriesOnBall hr0').analyticAt_of_mem ?_
    rw [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm]
    refine lt_of_lt_of_le (ENNReal.coe_lt_coe.2 ?_) hr
    rwa [Real.lt_toNNReal_iff_coe_lt, coe_nnNorm, Complex.norm_real, Real.norm_eq_abs]
  have h2 : AnalyticAt ℝ (fun u : ℝ => p.sum (u : ℂ)) u :=
    (h1.restrictScalars (𝕜 := ℝ)).comp (f := fun u : ℝ => (u : ℂ)) (ofRealCLM.analyticAt u)
  refine h2.congr (Eventually.of_forall fun u => ?_)
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) (gaussCoeff a b c) (u : ℂ) = _
  rw [FormalMultilinearSeries.ofScalarsSum_eq_tsum]
  rfl

/-- **The regular solution is unique**: a solution that is analytic at `0` is `F(0)` times the
series. -/
theorem eventuallyEq_gaussSeries_of_equation {F : ℝ → ℂ} (hc : ∀ k : ℕ, c + k ≠ 0)
    (hF : AnalyticAt ℝ F 0)
    (heq : ∀ᶠ u : ℝ in 𝓝[>] 0, (u * (1 - u) : ℂ) * deriv (deriv F) u
      + (c - (a + b + 1) * u) * deriv F u - a * b * F u = 0) :
    F =ᶠ[𝓝 0] fun u => F 0 * gaussSeries a b c u := by
  have hD : ∀ k, iteratedDeriv k F 0 = F 0 * iteratedDeriv k (gaussSeries a b c) 0 := by
    have hS : ∀ k, (c + k) * iteratedDeriv (k + 1) (gaussSeries a b c) 0
        = (a + k) * (b + k) * iteratedDeriv k (gaussSeries a b c) 0 := by
      intro k
      rw [iteratedDeriv_gaussSeries hc (k + 1) 0 (by simp),
        iteratedDeriv_gaussSeries hc k 0 (by simp), gaussSeries_zero, gaussSeries_zero,
        prod_range_succ]
      have := hc k
      field_simp
    intro k
    induction k with
    | zero => simp [gaussSeries_zero]
    | succ k ih =>
      refine mul_left_cancel₀ (hc k) ?_
      rw [recurrence_of_gauss_equation hF heq k, ih]
      linear_combination (-F 0) * hS k
  have hS := analyticAt_gaussSeries a b c (u := 0) (by simp)
  have hFS : AnalyticAt ℝ (fun u => F 0 * gaussSeries a b c u) 0 := analyticAt_const.mul hS
  have hd : AnalyticAt ℝ (F - fun u => F 0 * gaussSeries a b c u) 0 := hF.sub hFS
  have zero : ∀ k, iteratedDeriv k (F - fun u => F 0 * gaussSeries a b c u) 0 = 0 := fun k => by
    rw [iteratedDeriv_sub hF.contDiffAt hFS.contDiffAt,
      iteratedDeriv_const_mul_field, hD, sub_self]
  have top : analyticOrderAt (F - fun u => F 0 * gaussSeries a b c u) 0 = ⊤ :=
    ENat.eq_top_iff_forall_ge.2 fun n =>
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hd).2 fun k _ => zero k
  filter_upwards [analyticOrderAt_eq_top.1 top] with u hu
  exact sub_eq_zero.1 hu

/-- At `c = -m` a regular solution vanishes at `0`, unless `(a)_{m+1} (b)_{m+1} = 0`. -/
theorem eq_zero_of_gauss_equation_of_neg_nat {F : ℝ → ℂ} (hF : AnalyticAt ℝ F 0)
    (heq : ∀ᶠ u : ℝ in 𝓝[>] 0, (u * (1 - u) : ℂ) * deriv (deriv F) u
      + (c - (a + b + 1) * u) * deriv F u - a * b * F u = 0) {m : ℕ} (hc : c + m = 0)
    (ha : ∀ j ≤ m, a + j ≠ 0) (hb : ∀ j ≤ m, b + j ≠ 0) : F 0 = 0 := by
  have rec' := recurrence_of_gauss_equation hF heq
  have zero : ∀ j, j ≤ m → iteratedDeriv j F 0 = 0 → F 0 = 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj h0
      have e := rec' j
      rw [h0, mul_zero, eq_comm, mul_eq_zero] at e
      have hj' := Nat.le_of_succ_le hj
      exact ih hj' (e.resolve_left (mul_ne_zero (ha j hj') (hb j hj')))
  have e := rec' m
  rw [hc, zero_mul, eq_comm, mul_eq_zero] at e
  exact zero m le_rfl (e.resolve_left (mul_ne_zero (ha m le_rfl) (hb m le_rfl)))

/-- A series that stops is a polynomial, hence analytic everywhere. -/
theorem analyticAt_gaussSeries_of_eq_neg_nat {n : ℕ} (h : a = -n ∨ b = -n) (u : ℝ) :
    AnalyticAt ℝ (gaussSeries a b c) u := by
  have hpoly : gaussSeries a b c
      = fun u : ℝ => ∑ k ∈ range (n + 1), gaussCoeff a b c k * (u : ℂ) ^ k := by
    funext u
    refine tsum_eq_sum fun k hk => ?_
    rw [Finset.mem_range, not_lt, Nat.succ_le_iff] at hk
    rw [gaussCoeff_eq_zero h hk, zero_mul]
  rw [hpoly]
  exact Finset.analyticAt_fun_sum _ fun k _ =>
    analyticAt_const.mul ((ofRealCLM.analyticAt u).pow k)

/-- If `a + b + 1 = 2c`, so that the equation is symmetric under `u ↦ 1 - u`, a series that is
analytic everywhere does not vanish at `u = 1`. -/
theorem gaussSeries_one_ne_zero (hc : ∀ k : ℕ, c + k ≠ 0) (habc : a + b + 1 = 2 * c)
    (han : ∀ u : ℝ, AnalyticAt ℝ (gaussSeries a b c) u) : gaussSeries a b c 1 ≠ 0 := by
  intro h1
  set S := gaussSeries a b c with hS
  set T : ℝ → ℂ := fun v => S (1 - v) with hT
  have hTa : AnalyticAt ℝ T 0 :=
    (han _).comp (f := fun v : ℝ => 1 - v) (analyticAt_const.sub analyticAt_id)
  have dT : deriv T = fun v => -deriv S (1 - v) := funext fun v => deriv_comp_const_sub _ _ _
  have ddT : deriv (deriv T) = fun v => deriv (deriv S) (1 - v) := by
    funext v
    rw [dT, deriv.fun_neg, deriv_comp_const_sub, neg_neg]
  have hTode : ∀ᶠ v : ℝ in 𝓝[>] 0, (v * (1 - v) : ℂ) * deriv (deriv T) v
      + (c - (a + b + 1) * v) * deriv T v - a * b * T v = 0 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    have e := gaussSeries_equation (a := a) (b := b) hc (u := 1 - v)
      (abs_lt.2 ⟨by linarith [hv.2], sub_lt_self _ hv.1⟩)
    rw [ddT, dT]
    simp only [hT]
    rw [habc] at e ⊢
    rw [← hS] at e
    push_cast at e
    linear_combination e
  have h := eventuallyEq_gaussSeries_of_equation hc hTa hTode
  have hT0 : T 0 = 0 := by rw [hT]; simpa using h1
  have zero : S =ᶠ[𝓝 1] 0 := by
    have h2 : Tendsto (fun u : ℝ => 1 - u) (𝓝 1) (𝓝 0) := by
      simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).const_sub 1
    filter_upwards [h2.eventually h] with u hu
    rw [hT0, zero_mul, hT] at hu
    simpa using hu
  have := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (fun u _ => han u) isPreconnected_univ (mem_univ 1) zero (mem_univ 0)
  rw [hS, gaussSeries_zero] at this
  exact one_ne_zero this

end PhysicsMath.Mathematics
