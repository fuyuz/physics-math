module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.LiminfLimsup

/-!
# Time averages of functions and of trigonometric sums

The average `⟨f⟩_T = (1/T) ∫₀ᵀ f` of a function, its limit for `T → ∞` for finite sums
`∑ k, e^{i ω k t} c k`, the limit of the mean square of such a sum, and Chebyshev's inequality for
the fraction of the times at which a function is large. Pure mathematics; no physical assumption is
used.

## Main definitions
- `timeAverage f T`: `T⁻¹ • ∫ t in 0..T, f t`
- `oscillation ω t`: `e^{iωt}`
- `meanSquare s ω c`: `∑ p, ∑ q with ω q = ω p, Re (c p * conj (c q))`

## Main results
- `tendsto_timeAverage_sum`: only the constant terms survive the average
- `tendsto_timeAverage_sq_norm_sum`: the limit of the mean square is `meanSquare`
- `meanSquare_le`: it is at most `D ∑ ‖c p‖²` if no frequency occurs more than `D` times
- `timeAverage_sq_norm_sum_le`: an explicit bound for finite times
- `limsup_fraction_le`: Chebyshev's inequality in time
- `timeAverage_sqrt_le`: `⟨√g⟩ ≤ √⟨g⟩`
- `limsup_le_of_eventually_le_add_div`: a bound up to `C / T` bounds the upper limit

-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ComplexConjugate

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The average `(1/T) ∫₀ᵀ f t dt`. -/
noncomputable def timeAverage (f : ℝ → E) (T : ℝ) : E := T⁻¹ • ∫ t in (0 : ℝ)..T, f t

/-- The oscillation `e^{iωt}`. -/
noncomputable def oscillation (ω t : ℝ) : ℂ := Complex.exp (((ω * t : ℝ) : ℂ) * Complex.I)

theorem norm_oscillation (ω t : ℝ) : ‖oscillation ω t‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem oscillation_zero_left (t : ℝ) : oscillation 0 t = 1 := by
  simp [oscillation]

theorem oscillation_zero_right (ω : ℝ) : oscillation ω 0 = 1 := by
  simp [oscillation]

theorem oscillation_add (ω t s : ℝ) :
    oscillation ω (t + s) = oscillation ω t * oscillation ω s := by
  rw [oscillation, oscillation, oscillation, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_oscillation (ω t : ℝ) : conj (oscillation ω t) = oscillation (-ω) t := by
  rw [oscillation, oscillation, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
    Complex.conj_I]
  congr 1
  push_cast
  ring

theorem oscillation_mul_oscillation (ω ν t : ℝ) :
    oscillation ω t * oscillation ν t = oscillation (ω + ν) t := by
  rw [oscillation, oscillation, oscillation, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem conj_oscillation_mul_oscillation (ω t : ℝ) :
    conj (oscillation ω t) * oscillation ω t = 1 := by
  rw [Complex.conj_mul', norm_oscillation, Complex.ofReal_one, one_pow]

/-- `|e^{ixt} - e^{iyt}| ≤ |t| |x - y|`. -/
theorem norm_oscillation_sub_le (x y t : ℝ) :
    ‖oscillation x t - oscillation y t‖ ≤ |t| * |x - y| := by
  have h : oscillation x t - oscillation y t
      = oscillation y t * (oscillation (x - y) t - 1) := by
    rw [mul_sub, mul_one, oscillation_mul_oscillation, add_sub_cancel]
  rw [h, norm_mul, norm_oscillation, one_mul, oscillation, mul_comm _ Complex.I]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans_eq ?_
  rw [Real.norm_eq_abs, abs_mul, mul_comm]

@[fun_prop]
theorem continuous_oscillation (ω : ℝ) : Continuous (oscillation ω) := by
  unfold oscillation
  fun_prop

/-- `de^{iωt}/dt = iω e^{iωt}`. -/
theorem hasDerivAt_oscillation (ω t : ℝ) :
    HasDerivAt (oscillation ω) ((ω : ℂ) * Complex.I * oscillation ω t) t := by
  have h : HasDerivAt (fun s : ℝ => ((ω * s : ℝ) : ℂ) * Complex.I) ((ω : ℂ) * Complex.I) t := by
    refine ((((hasDerivAt_id t).const_mul ω).ofReal_comp).mul_const Complex.I).congr_deriv ?_
    rw [mul_one]
  exact h.cexp.congr_deriv (mul_comm _ _)

theorem norm_timeAverage_oscillation_le {ω T : ℝ} (hω : ω ≠ 0) (hT : 0 < T) :
    ‖timeAverage (oscillation ω) T‖ ≤ 2 / (|ω| * T) := by
  have hc : (ω : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) Complex.I_ne_zero
  have h : ∫ t in (0 : ℝ)..T, oscillation ω t
      = (oscillation ω T - oscillation ω 0) / ((ω : ℂ) * Complex.I) := by
    have h1 : oscillation ω = fun t : ℝ => Complex.exp ((ω : ℂ) * Complex.I * t) := by
      funext t
      rw [oscillation]
      congr 1
      push_cast
      ring
    rw [h1, integral_exp_mul_complex hc]
  have h2 : ‖oscillation ω T - oscillation ω 0‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_oscillation, norm_oscillation]
    norm_num
  rw [timeAverage, h, norm_smul, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
    norm_inv, Real.norm_of_nonneg hT.le, Real.norm_eq_abs]
  have hω' : 0 < |ω| := abs_pos.mpr hω
  calc T⁻¹ * (‖oscillation ω T - oscillation ω 0‖ / |ω|) ≤ T⁻¹ * (2 / |ω|) := by gcongr
    _ = 2 / (|ω| * T) := by field_simp

theorem timeAverage_const [CompleteSpace E] (c : E) {T : ℝ} (hT : T ≠ 0) :
    timeAverage (fun _ => c) T = c := by
  rw [timeAverage, intervalIntegral.integral_const, sub_zero, inv_smul_smul₀ hT]

theorem tendsto_timeAverage_oscillation (ω : ℝ) :
    Tendsto (timeAverage (oscillation ω)) atTop (𝓝 (if ω = 0 then 1 else 0)) := by
  split_ifs with hω
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    have h : oscillation ω = fun _ => 1 := funext fun t => by rw [hω, oscillation_zero_left]
    rw [h, timeAverage_const _ hT.ne']
  · have h : Tendsto (fun T : ℝ => 2 / (|ω| * T)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (abs_pos.mpr hω))
    refine squeeze_zero_norm' ?_ h
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact norm_timeAverage_oscillation_le hω hT

theorem timeAverage_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → E}
    (hf : ∀ i ∈ s, Continuous (f i)) (T : ℝ) :
    timeAverage (fun t => ∑ i ∈ s, f i t) T = ∑ i ∈ s, timeAverage (f i) T := by
  simp only [timeAverage]
  rw [intervalIntegral.integral_finsetSum fun i hi => (hf i hi).intervalIntegrable _ _,
    Finset.smul_sum]

theorem timeAverage_oscillation_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] (ω : ℝ) (c : F) (T : ℝ) :
    timeAverage (fun t => oscillation ω t • c) T = timeAverage (oscillation ω) T • c := by
  rw [timeAverage, timeAverage, intervalIntegral.integral_smul_const, smul_assoc]

/-- **Only the constant terms survive the average**: the average of `∑ e^{iω k t} • c k` tends to
the sum of the `c k` with `ω k = 0`. -/
theorem tendsto_timeAverage_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {ι : Type*} (s : Finset ι) (ω : ι → ℝ) (c : ι → F) :
    Tendsto (timeAverage fun t => ∑ i ∈ s, oscillation (ω i) t • c i) atTop
      (𝓝 (∑ i ∈ s with ω i = 0, c i)) := by
  have h : (timeAverage fun t => ∑ i ∈ s, oscillation (ω i) t • c i)
      = fun T => ∑ i ∈ s, timeAverage (oscillation (ω i)) T • c i := by
    funext T
    rw [timeAverage_sum s fun i _ => by fun_prop]
    exact Finset.sum_congr rfl fun i _ => timeAverage_oscillation_smul _ _ _
  rw [h, Finset.sum_filter]
  refine tendsto_finsetSum _ fun i _ => ?_
  have h1 := (tendsto_timeAverage_oscillation (ω i)).smul_const (c i)
  rwa [ite_smul, one_smul, zero_smul] at h1

/-! ### Mean squares -/

variable {ι : Type*}

/-- The limit of the mean square of `∑ p, e^{iω p t} c p`: only pairs of equal frequencies
contribute. -/
noncomputable def meanSquare (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) : ℝ :=
  ∑ p ∈ s, ∑ q ∈ s with ω q = ω p, (c p * conj (c q)).re

theorem sq_norm_sum_oscillation (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) (t : ℝ) :
    ‖∑ p ∈ s, oscillation (ω p) t * c p‖ ^ 2
      = ∑ p ∈ s, ∑ q ∈ s, (oscillation (ω p - ω q) t * (c p * conj (c q))).re := by
  have h : ((‖∑ p ∈ s, oscillation (ω p) t * c p‖ ^ 2 : ℝ) : ℂ)
      = ∑ p ∈ s, ∑ q ∈ s, oscillation (ω p - ω q) t * (c p * conj (c q)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, conj_oscillation, sub_eq_add_neg, ← oscillation_mul_oscillation]
    ring
  have := congrArg Complex.re h
  simpa only [Complex.ofReal_re, Complex.re_sum] using this

theorem timeAverage_re {f : ℝ → ℂ} (hf : Continuous f) (T : ℝ) :
    timeAverage (fun t => (f t).re) T = (timeAverage f T).re := by
  have h := Complex.reCLM.intervalIntegral_comp_comm (μ := volume)
    (hf.intervalIntegrable 0 T)
  simp only [Complex.reCLM_apply] at h
  rw [timeAverage, timeAverage, Complex.smul_re, h]

theorem timeAverage_sq_norm_sum (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) (T : ℝ) :
    timeAverage (fun t => ‖∑ p ∈ s, oscillation (ω p) t * c p‖ ^ 2) T
      = ∑ p ∈ s, ∑ q ∈ s,
          (timeAverage (oscillation (ω p - ω q)) T * (c p * conj (c q))).re := by
  simp only [sq_norm_sum_oscillation]
  rw [timeAverage_sum s fun p _ => by fun_prop]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [timeAverage_sum s fun q _ => by fun_prop]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [timeAverage_re (by fun_prop)]
  exact congrArg Complex.re
    (timeAverage_oscillation_smul (ω p - ω q) (c p * conj (c q)) T)

/-- **The mean square has a limit**, `meanSquare s ω c`. -/
theorem tendsto_timeAverage_sq_norm_sum (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) :
    Tendsto (timeAverage fun t => ‖∑ p ∈ s, oscillation (ω p) t * c p‖ ^ 2) atTop
      (𝓝 (meanSquare s ω c)) := by
  rw [funext (timeAverage_sq_norm_sum s ω c)]
  refine tendsto_finsetSum _ fun p _ => ?_
  rw [Finset.sum_filter]
  refine tendsto_finsetSum _ fun q _ => ?_
  have h := ((tendsto_timeAverage_oscillation (ω p - ω q)).mul_const
    (c p * conj (c q)))
  have h' := (Complex.continuous_re.tendsto _).comp h
  have hlim : ((if ω p - ω q = 0 then 1 else 0 : ℂ) * (c p * conj (c q))).re
      = if ω q = ω p then (c p * conj (c q)).re else 0 := by
    by_cases hpq : ω q = ω p
    · simp [hpq]
    · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hpq)), ite_eq_right hpq, zero_mul,
        Complex.zero_re]
  rw [hlim] at h'
  exact h'

/-- If no frequency occurs more than `D` times, the mean square is at most `D ∑ ‖c p‖²`. -/
theorem meanSquare_le (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) {D : ℕ}
    (hD : ∀ p ∈ s, (s.filter fun q => ω q = ω p).card ≤ D) :
    meanSquare s ω c ≤ D * ∑ p ∈ s, ‖c p‖ ^ 2 := by
  have hcount : ∑ p ∈ s, ∑ q ∈ s with ω q = ω p, ‖c q‖ ^ 2
      = ∑ p ∈ s, ∑ q ∈ s with ω q = ω p, ‖c p‖ ^ 2 := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    simp only [eq_comm]
  have hle : ∑ p ∈ s, ∑ q ∈ s with ω q = ω p, ‖c p‖ ^ 2 ≤ D * ∑ p ∈ s, ‖c p‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (mod_cast hD p hp) (sq_nonneg _)
  have h : meanSquare s ω c
      ≤ ∑ p ∈ s, ∑ q ∈ s with ω q = ω p, (‖c p‖ ^ 2 + ‖c q‖ ^ 2) / 2 := by
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖c p‖ - ‖c q‖)]
  simp only [← Finset.sum_div, Finset.sum_add_distrib] at h
  rw [hcount] at h
  linarith

/-- For pairwise different frequencies the mean square is `∑ ‖c p‖²`. -/
theorem meanSquare_of_injOn (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) (hω : Set.InjOn ω s) :
    meanSquare s ω c = ∑ p ∈ s, ‖c p‖ ^ 2 := by
  classical
  refine Finset.sum_congr rfl fun p hp => ?_
  have h : s.filter (fun q => ω q = ω p) = {p} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun h => hω h.1 hp h.2, fun h => ?_⟩
    rw [h]
    exact ⟨hp, rfl⟩
  rw [h, Finset.sum_singleton, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- **A bound for finite times**: if two different frequencies differ by at least `g`, the mean
square over `[0, T]` is at most `(1 + 2 N / (g T)) ∑ ‖c p‖²`, with `N` the number of terms. -/
theorem timeAverage_sq_norm_sum_le (s : Finset ι) (ω : ι → ℝ) (c : ι → ℂ) {g T : ℝ}
    (hg : 0 < g) (hT : 0 < T) (hsep : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → g ≤ |ω p - ω q|) :
    timeAverage (fun t => ‖∑ p ∈ s, oscillation (ω p) t * c p‖ ^ 2) T
      ≤ (1 + 2 * s.card / (g * T)) * ∑ p ∈ s, ‖c p‖ ^ 2 := by
  classical
  have hC : (0 : ℝ) ≤ 2 / (g * T) := by positivity
  have hterm : ∀ p ∈ s, ∀ q ∈ s,
      (timeAverage (oscillation (ω p - ω q)) T * (c p * conj (c q))).re
        ≤ (if p = q then ‖c p‖ ^ 2 else 0)
          + 2 / (g * T) * ((‖c p‖ ^ 2 + ‖c q‖ ^ 2) / 2) := by
    intro p hp q hq
    split_ifs with h
    · have h1 : oscillation (ω p - ω q) = fun _ => 1 :=
        funext fun t => by rw [h, sub_self, oscillation_zero_left]
      rw [h1, timeAverage_const _ hT.ne', one_mul, h, Complex.mul_conj', ← Complex.ofReal_pow,
        Complex.ofReal_re]
      exact le_add_of_nonneg_right (mul_nonneg hC (by positivity))
    · have hω : g ≤ |ω p - ω q| := hsep p hp q hq h
      have hne : ω p - ω q ≠ 0 := abs_pos.mp (hg.trans_le hω)
      have h1 : ‖timeAverage (oscillation (ω p - ω q)) T‖ ≤ 2 / (g * T) :=
        (norm_timeAverage_oscillation_le hne hT).trans (by gcongr)
      have h2 : ‖c p‖ * ‖c q‖ ≤ (‖c p‖ ^ 2 + ‖c q‖ ^ 2) / 2 := by
        nlinarith [sq_nonneg (‖c p‖ - ‖c q‖)]
      rw [zero_add]
      refine (Complex.re_le_norm _).trans ?_
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul h1 h2 (by positivity) hC
  rw [timeAverage_sq_norm_sum]
  refine (Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq).trans ?_
  have h1 : ∑ p ∈ s, ∑ q ∈ s, (‖c p‖ ^ 2 + ‖c q‖ ^ 2) / 2 = s.card * ∑ p ∈ s, ‖c p‖ ^ 2 := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h1, Finset.sum_ite_eq]
  rw [Finset.sum_ite_mem, Finset.inter_self]
  apply le_of_eq
  ring

/-! ### Inequalities -/

theorem timeAverage_nonneg {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t) {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ timeAverage f T :=
  smul_nonneg (inv_nonneg.mpr hT) (intervalIntegral.integral_nonneg hT fun t _ => hf t)

theorem timeAverage_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ t, f t ≤ g t) {T : ℝ} (hT : 0 ≤ T) : timeAverage f T ≤ timeAverage g T :=
  smul_le_smul_of_nonneg_left (intervalIntegral.integral_mono_on hT
    (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun t _ => h t) (inv_nonneg.mpr hT)

theorem timeAverage_const_mul (a : ℝ) (f : ℝ → ℝ) (T : ℝ) :
    timeAverage (fun t => a * f t) T = a * timeAverage f T := by
  simp only [timeAverage, intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

/-- `⟨√g⟩_T ≤ √⟨g⟩_T` for a continuous nonnegative function. -/
theorem timeAverage_sqrt_le {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, 0 ≤ g t) {T : ℝ}
    (hT : 0 < T) : timeAverage (fun t => Real.sqrt (g t)) T ≤ Real.sqrt (timeAverage g T) := by
  set m := timeAverage (fun t => Real.sqrt (g t)) T with hm
  have hs : IntervalIntegrable (fun t => Real.sqrt (g t)) volume 0 T :=
    hg.sqrt.intervalIntegrable _ _
  have hg' : IntervalIntegrable g volume 0 T := hg.intervalIntegrable _ _
  have h : (0 : ℝ) ≤ ∫ t in (0 : ℝ)..T, (g t - 2 * m * Real.sqrt (g t) + m ^ 2) := by
    refine intervalIntegral.integral_nonneg hT.le fun t _ => ?_
    have h1 := sq_nonneg (Real.sqrt (g t) - m)
    have h2 := Real.sq_sqrt (h0 t)
    linear_combination h1 + h2
  rw [intervalIntegral.integral_add (hg'.sub (hs.const_mul _)) intervalIntegrable_const,
    intervalIntegral.integral_sub hg' (hs.const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have h1 : ∫ t in (0 : ℝ)..T, Real.sqrt (g t) = T * m := by
    rw [hm, timeAverage, smul_eq_mul, mul_inv_cancel_left₀ hT.ne']
  have h2 : ∫ t in (0 : ℝ)..T, g t = T * timeAverage g T := by
    rw [timeAverage, smul_eq_mul, mul_inv_cancel_left₀ hT.ne']
  rw [h1, h2] at h
  refine Real.le_sqrt_of_sq_le (le_of_mul_le_mul_left ?_ hT)
  linear_combination h

/-- **Chebyshev in time**: the fraction of the times in `[0, T]` with `ε ≤ f t` is at most
`⟨f²⟩_T / ε²`. -/
theorem fraction_le_timeAverage_sq {f : ℝ → ℝ} (hf : Continuous f) {ε T : ℝ} (hε : 0 < ε)
    (hT : 0 < T) :
    volume.real {t ∈ Icc 0 T | ε ≤ f t} / T ≤ timeAverage (fun t => f t ^ 2) T / ε ^ 2 := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := volume.restrict (Icc 0 T))
    (f := fun t => f t ^ 2) (Eventually.of_forall fun t => sq_nonneg _)
    ((hf.pow 2).integrableOn_Icc) (ε ^ 2)
  have hsub : {t ∈ Icc 0 T | ε ≤ f t} ⊆ {t ∈ Icc 0 T | ε ^ 2 ≤ f t ^ 2} :=
    fun t ht => ⟨ht.1, pow_le_pow_left₀ hε.le ht.2 2⟩
  have hfin : volume {t ∈ Icc 0 T | ε ^ 2 ≤ f t ^ 2} ≠ ⊤ :=
    measure_ne_top_of_subset (fun t ht => ht.1) measure_Icc_lt_top.ne
  have h1 : volume.real {t ∈ Icc 0 T | ε ≤ f t}
      ≤ (volume.restrict (Icc 0 T)).real {t | ε ^ 2 ≤ f t ^ 2} := by
    rw [measureReal_restrict_apply' measurableSet_Icc, inter_comm]
    exact measureReal_mono hsub hfin
  have h2 : ∫ t in Icc 0 T, f t ^ 2 = ∫ t in (0 : ℝ)..T, f t ^ 2 := by
    rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
  rw [h2] at h
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg ε)).trans h
  rw [timeAverage, smul_eq_mul, div_le_div_iff₀ hT (pow_pos hε 2), inv_mul_eq_div,
    div_mul_cancel₀ _ hT.ne', mul_comm]
  exact h3

/-- **Chebyshev in time, long times**: if the mean square of `f` tends to `L ≤ B`, the fraction of
the times with `ε ≤ f t` has an upper limit of at most `B / ε²`. -/
theorem limsup_fraction_le {f : ℝ → ℝ} (hf : Continuous f) {ε L B : ℝ} (hε : 0 < ε)
    (hL : Tendsto (timeAverage fun t => f t ^ 2) atTop (𝓝 L)) (hLB : L ≤ B) :
    limsup (fun T => volume.real {t ∈ Icc 0 T | ε ≤ f t} / T) atTop ≤ B / ε ^ 2 := by
  have h := hL.div_const (ε ^ 2)
  have hle : (fun T => volume.real {t ∈ Icc 0 T | ε ≤ f t} / T)
      ≤ᶠ[atTop] fun T => timeAverage (fun t => f t ^ 2) T / ε ^ 2 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
    exact fraction_le_timeAverage_sq hf hε hT
  have hco : IsCoboundedUnder (· ≤ ·) atTop
      fun T => volume.real {t ∈ Icc 0 T | ε ≤ f t} / T := by
    refine isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact div_nonneg measureReal_nonneg hT
  refine (limsup_le_limsup hle hco h.isBoundedUnder_le).trans ?_
  rw [h.limsup_eq]
  gcongr

/-- If eventually `m ≤ f T ≤ B + C / T`, the upper limit of `f` is at most `B`. -/
theorem limsup_le_of_eventually_le_add_div {f : ℝ → ℝ} {m B C : ℝ} (hm : ∀ᶠ T in atTop, m ≤ f T)
    (hle : ∀ᶠ T in atTop, f T ≤ B + C / T) : limsup f atTop ≤ B := by
  have lim : Tendsto (fun T : ℝ => B + C / T) atTop (𝓝 B) := by
    simpa using (tendsto_const_nhds (x := B)).add (Tendsto.const_div_atTop tendsto_id C)
  exact (limsup_le_limsup hle (isCoboundedUnder_le_of_eventually_le _ hm)
    lim.isBoundedUnder_le).trans_eq lim.limsup_eq

end PhysicsMath.Mathematics
