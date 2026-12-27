module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Existence of Brownian motion

Mathlib defines Brownian motion (`ProbabilityTheory.IsBrownianReal`) and has the Kolmogorov
extension theorem. Here the two are combined, and a continuous modification is constructed, so that
Brownian motion exists.

The extension theorem gives a measure on `ℝ≥0 → ℝ` under which the coordinates have the finite
dimensional distributions of Brownian motion. For each path, `dyadicInterpolation` is the piecewise
linear function that agrees with it at the multiples of `2⁻ⁿ`. A tail estimate and the
Borel–Cantelli lemma show that almost surely these interpolations converge uniformly on every
bounded interval, and that the limit at each time `t` is almost surely the value of the path at `t`.
This is the argument of the Kolmogorov–Chentsov theorem, specialized to Gaussian increments.

## Main results
- `exists_brownian`: there is a Brownian motion that starts at `0`, is continuous for every outcome
  and is measurable at every time

## References
- P. Mörters, Y. Peres, *Brownian Motion*, Theorem 1.3 and §1.2
-/

@[expose] public section

open MeasureTheory ProbabilityTheory ProbabilityTheory.BrownianReal Filter Set Real
open scoped NNReal ENNReal Topology

namespace PhysicsMath.Mathematics

/-! ### Piecewise linear interpolation on the dyadic grid -/

/-- The `k`-th point `k 2⁻ⁿ` of the dyadic grid of level `n`. -/
noncomputable def dyadicPoint (n k : ℕ) : ℝ≥0 :=
  k / 2 ^ n

/-- The piecewise linear function that agrees with `f` at the multiples of `2⁻ⁿ`. -/
noncomputable def dyadicInterpolation (f : ℝ≥0 → ℝ) (n : ℕ) (t : ℝ≥0) : ℝ :=
  f (dyadicPoint n ⌊t * 2 ^ n⌋₊)
    + ((t : ℝ) * 2 ^ n - ⌊t * 2 ^ n⌋₊)
      * (f (dyadicPoint n (⌊t * 2 ^ n⌋₊ + 1)) - f (dyadicPoint n ⌊t * 2 ^ n⌋₊))

theorem dyadicPoint_succ_two_mul (n k : ℕ) : dyadicPoint (n + 1) (2 * k) = dyadicPoint n k := by
  unfold dyadicPoint
  rw [pow_succ']
  push_cast
  rw [mul_div_mul_left _ _ two_ne_zero]

private theorem coe_mul_two_pow_sub_floor_mem (t : ℝ≥0) (n : ℕ) :
    (t : ℝ) * 2 ^ n - ⌊t * 2 ^ n⌋₊ ∈ Ico (0 : ℝ) 1 := by
  have h1 : ((⌊t * 2 ^ n⌋₊ : ℝ≥0) : ℝ) ≤ ((t * 2 ^ n : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.2 (Nat.floor_le (zero_le))
  have h2 : ((t * 2 ^ n : ℝ≥0) : ℝ) < ((⌊t * 2 ^ n⌋₊ + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_lt_coe.2 (Nat.lt_floor_add_one _)
  push_cast at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- The interpolation is continuous. -/
theorem continuous_dyadicInterpolation (f : ℝ≥0 → ℝ) (n : ℕ) :
    Continuous (dyadicInterpolation f n) := by
  have hpos : (0 : ℝ≥0) < 2 ^ n := by positivity
  have key : ∀ K : ℕ, ContinuousOn (dyadicInterpolation f n) (Icc 0 (dyadicPoint n K)) := by
    intro K
    induction K with
    | zero =>
      have : Icc (0 : ℝ≥0) (dyadicPoint n 0) = {0} := by simp [dyadicPoint]
      rw [this]
      exact continuousOn_singleton _ _
    | succ K ih =>
      have hle : dyadicPoint n K ≤ dyadicPoint n (K + 1) := by
        unfold dyadicPoint
        gcongr
        exact_mod_cast Nat.le_succ K
      rw [← Icc_union_Icc_eq_Icc zero_le hle]
      refine ih.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
      have haff : Continuous fun t : ℝ≥0 => f (dyadicPoint n K)
          + ((t : ℝ) * 2 ^ n - K) * (f (dyadicPoint n (K + 1)) - f (dyadicPoint n K)) := by
        fun_prop
      refine haff.continuousOn.congr fun t ht => ?_
      have h1 : (K : ℝ≥0) ≤ t * 2 ^ n := (div_le_iff₀ hpos).1 ht.1
      have h2 : t * 2 ^ n ≤ (K + 1 : ℕ) := (le_div_iff₀ hpos).1 ht.2
      rcases h2.lt_or_eq with h | h
      · have hfl : ⌊t * 2 ^ n⌋₊ = K :=
          (Nat.floor_eq_iff zero_le).2 ⟨h1, by exact_mod_cast h⟩
        simp only [dyadicInterpolation, hfl]
      · have hfl : ⌊t * 2 ^ n⌋₊ = K + 1 := by rw [h, Nat.floor_natCast]
        have hr : (t : ℝ) * 2 ^ n = K + 1 := by
          have := congrArg NNReal.toReal h
          push_cast at this
          exact this
        simp only [dyadicInterpolation, hfl, hr]
        push_cast
        ring
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨K, hK⟩ := exists_nat_gt ((t + 1) * 2 ^ n)
  refine (key K).continuousAt ?_
  have htK : t + 1 < dyadicPoint n K := (lt_div_iff₀ hpos).2 hK
  have : Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (lt_add_of_pos_right t one_pos)
  exact mem_of_superset this fun s hs => ⟨zero_le, (le_of_lt hs).trans htK.le⟩

/-- Refining the grid changes the interpolation by at most the largest increment of the finer
grid. -/
theorem abs_dyadicInterpolation_succ_sub_le {f : ℝ≥0 → ℝ} {n : ℕ} {t : ℝ≥0} {δ : ℝ}
    (hδ : ∀ j, j ≤ 2 * ⌊t * 2 ^ n⌋₊ + 1 →
      |f (dyadicPoint (n + 1) (j + 1)) - f (dyadicPoint (n + 1) j)| ≤ δ) :
    |dyadicInterpolation f (n + 1) t - dyadicInterpolation f n t| ≤ δ := by
  set k := ⌊t * 2 ^ n⌋₊ with hk
  set θ : ℝ := (t : ℝ) * 2 ^ n - k with hθ
  have hθmem : θ ∈ Ico (0 : ℝ) 1 := coe_mul_two_pow_sub_floor_mem t n
  have h1 := hδ (2 * k) (by omega)
  have h2 := hδ (2 * k + 1) le_rfl
  rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dyadicPoint_succ_two_mul] at h2
  rw [dyadicPoint_succ_two_mul] at h1
  set a := f (dyadicPoint n k) with ha
  set b := f (dyadicPoint n (k + 1)) with hb
  set c := f (dyadicPoint (n + 1) (2 * k + 1)) with hc
  have hold : dyadicInterpolation f n t = a + θ * (b - a) := rfl
  have hfine : (t : ℝ) * 2 ^ (n + 1) = 2 * k + 2 * θ := by rw [hθ, pow_succ]; ring
  have hfine' : ((t * 2 ^ (n + 1) : ℝ≥0) : ℝ) = 2 * k + 2 * θ := by push_cast; exact hfine
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans h1
  rcases lt_or_ge θ (1 / 2) with h | h
  · have hfl : ⌊t * 2 ^ (n + 1)⌋₊ = 2 * k := by
      refine (Nat.floor_eq_iff zero_le).2 ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, hfine']; push_cast; linarith [hθmem.1]
      · rw [← NNReal.coe_lt_coe, hfine']; push_cast; linarith
    have hnew : dyadicInterpolation f (n + 1) t = a + 2 * θ * (c - a) := by
      simp only [dyadicInterpolation, hfl, dyadicPoint_succ_two_mul, hfine, ← ha, ← hc]
      push_cast
      ring
    have hdiff : a + 2 * θ * (c - a) - (a + θ * (b - a)) = θ * ((c - a) - (b - c)) := by ring
    rw [hnew, hold, hdiff, abs_mul, abs_of_nonneg hθmem.1]
    calc θ * |(c - a) - (b - c)| ≤ (1 / 2) * (δ + δ) := by
          exact mul_le_mul h.le ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
            (by norm_num)
      _ = δ := by ring
  · have hfl : ⌊t * 2 ^ (n + 1)⌋₊ = 2 * k + 1 := by
      refine (Nat.floor_eq_iff zero_le).2 ⟨?_, ?_⟩
      · rw [← NNReal.coe_le_coe, hfine']; push_cast; linarith
      · rw [← NNReal.coe_lt_coe, hfine']; push_cast; linarith [hθmem.2]
    have hnew : dyadicInterpolation f (n + 1) t = c + (2 * θ - 1) * (b - c) := by
      simp only [dyadicInterpolation, hfl, hfine]
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, dyadicPoint_succ_two_mul, ← hb, ← hc]
      push_cast
      ring
    have hdiff : c + (2 * θ - 1) * (b - c) - (a + θ * (b - a))
        = (1 - θ) * ((c - a) - (b - c)) := by ring
    have h1θ : 0 ≤ 1 - θ := by linarith [hθmem.2]
    rw [hnew, hold, hdiff, abs_mul, abs_of_nonneg h1θ]
    calc (1 - θ) * |(c - a) - (b - c)| ≤ (1 / 2) * (δ + δ) := by
          exact mul_le_mul (by linarith) ((abs_sub _ _).trans (add_le_add h1 h2)) (abs_nonneg _)
            (by norm_num)
      _ = δ := by ring

/-! ### A tail estimate -/

/-- A Gaussian variable of variance `v` exceeds `ε` in absolute value with probability at most a
constant times `v² / ε⁴`. -/
theorem measure_le_abs_gaussianReal_le {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    gaussianReal 0 v {x | ε ≤ |x|} ≤ ENNReal.ofReal (48 * exp (1 / 2) * v ^ 2 / ε ^ 4) := by
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_of_ne_zero hv)
  set s : ℝ := (√v)⁻¹ with hs
  have hs0 : 0 < s := inv_pos.2 (sqrt_pos.2 hv0)
  have hs2 : (v : ℝ) * s ^ 2 = 1 := by
    rw [hs, inv_pow, sq_sqrt hv0.le, mul_inv_cancel₀ hv0.ne']
  set g : ℝ → ℝ := fun x => 24 * (exp (s * x) + exp (-s * x)) / (s ^ 4 * ε ^ 4) with hg
  have hgint : Integrable g (gaussianReal 0 v) :=
    (((integrable_exp_mul_gaussianReal s).add
      (integrable_exp_mul_gaussianReal (-s))).const_mul 24).div_const _
  have hg0 : ∀ x, 0 ≤ g x := fun x => by positivity
  have hmgf : ∀ a : ℝ, a ^ 2 = s ^ 2 → ∫ x, exp (a * x) ∂gaussianReal 0 v = exp (1 / 2) := by
    intro a ha
    have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := v)) a
    simp only [mgf, id, zero_mul, zero_add, ha, hs2] at h
    exact h
  have hgI : ∫ x, g x ∂gaussianReal 0 v = 48 * exp (1 / 2) * v ^ 2 / ε ^ 4 := by
    simp only [hg]
    rw [integral_div, integral_const_mul,
      integral_add (integrable_exp_mul_gaussianReal s) (integrable_exp_mul_gaussianReal (-s)),
      hmgf s rfl, hmgf (-s) (neg_sq s)]
    have hs4 : s ^ 4 = ((v : ℝ) ^ 2)⁻¹ := by
      have : (s ^ 2) = (v : ℝ)⁻¹ := eq_inv_of_mul_eq_one_right hs2
      rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, this, inv_pow]
    rw [hs4]
    field_simp
    ring
  have hsub : {x : ℝ | ε ≤ |x|} ⊆ {x | 1 ≤ g x} := by
    intro x hx
    have hy : (s * ε) ^ 4 ≤ (s * |x|) ^ 4 := by
      have : ε ≤ |x| := hx
      gcongr
    have h1 := pow_div_factorial_le_exp (s * |x|) (by positivity) 4
    have h2 : exp (s * |x|) ≤ exp (s * x) + exp (-s * x) := by
      rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
      · linarith [exp_pos (-s * x)]
      · rw [mul_neg, ← neg_mul]
        linarith [exp_pos (s * x)]
    have h3 : (s * |x|) ^ 4 / 24 ≤ exp (s * x) + exp (-s * x) := by
      have : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
      rw [this] at h1
      exact h1.trans h2
    change 1 ≤ g x
    simp only [hg]
    rw [one_le_div (by positivity), ← mul_pow]
    linarith
  calc gaussianReal 0 v {x | ε ≤ |x|} ≤ gaussianReal 0 v {x | 1 ≤ g x} := measure_mono hsub
    _ = ENNReal.ofReal ((gaussianReal 0 v).real {x | 1 ≤ g x}) :=
      (ofReal_measureReal (measure_ne_top _ _)).symm
    _ ≤ ENNReal.ofReal (48 * exp (1 / 2) * v ^ 2 / ε ^ 4) := by
      refine ENNReal.ofReal_le_ofReal ?_
      have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hg0) hgint 1
      rw [one_mul, hgI] at h
      exact h

/-! ### The construction -/

/-- The measure on all functions `ℝ≥0 → ℝ` under which the values have the finite-dimensional
distributions of Brownian motion. It comes from the Kolmogorov extension theorem. -/
noncomputable def preBrownianMeasure : Measure (ℝ≥0 → ℝ) :=
  projectiveLimit (α := fun _ => ℝ) projectiveFamily isProjectiveMeasureFamily_projectiveFamily

/-- The coordinates are a pre-Brownian motion. -/
theorem isPreBrownianReal_preBrownianMeasure :
    IsPreBrownianReal (fun t (ω : ℝ≥0 → ℝ) => ω t) preBrownianMeasure where
  hasLaw I :=
    { aemeasurable := (Finset.measurable_restrict I).aemeasurable
      map_eq := isProjectiveLimit_projectiveLimit
        (α := fun _ : ℝ≥0 => ℝ) isProjectiveMeasureFamily_projectiveFamily I }

instance : IsProbabilityMeasure preBrownianMeasure :=
  isPreBrownianReal_preBrownianMeasure.isGaussianProcess.isProbabilityMeasure

/-- The bound `(7/8)ⁿ` on the increments of level `n`. -/
private noncomputable def incrementBound (n : ℕ) : ℝ :=
  (7 / 8) ^ n

/-- The paths with an increment of at least `(7/8)ⁿ` between two points `s`, `t` that are at most
`2⁻ⁿ` apart. -/
private noncomputable def largeIncrement (n : ℕ) (s t : ℝ≥0) : Set (ℝ≥0 → ℝ) :=
  {ω | incrementBound n ≤ |ω s - ω t|}

private theorem measurableSet_largeIncrement (n : ℕ) (s t : ℝ≥0) :
    MeasurableSet (largeIncrement n s t) :=
  measurableSet_le measurable_const
    (continuous_abs.measurable.comp ((measurable_pi_apply s).sub (measurable_pi_apply t)))

private theorem measure_largeIncrement_le {n : ℕ} {s t : ℝ≥0} (h : dist s t ≤ (1 / 2) ^ n) :
    preBrownianMeasure (largeIncrement n s t)
      ≤ ENNReal.ofReal (48 * exp (1 / 2) * ((1 / 4) ^ n / incrementBound n ^ 4)) := by
  have hb : 0 < incrementBound n := by unfold incrementBound; positivity
  rcases eq_or_ne s t with rfl | hst
  · have : largeIncrement n s s = ∅ := by
      ext ω
      simp [largeIncrement, hb]
    simp [this]
  have hlaw := isPreBrownianReal_preBrownianMeasure.hasLaw_sub s t
  have hv : nnDist s.val t.val ≠ 0 := by
    rw [Ne, nnDist_eq_zero]
    exact fun h => hst (NNReal.eq h)
  have hmeas : MeasurableSet {x : ℝ | incrementBound n ≤ |x|} :=
    measurableSet_le measurable_const continuous_abs.measurable
  have heq : preBrownianMeasure (largeIncrement n s t)
      = (preBrownianMeasure.map ((fun ω => ω s) - fun ω => ω t))
          {x | incrementBound n ≤ |x|} := by
    rw [Measure.map_apply_of_aemeasurable hlaw.aemeasurable hmeas]
    rfl
  rw [heq, hlaw.map_eq]
  refine (measure_le_abs_gaussianReal_le hv hb).trans (ENNReal.ofReal_le_ofReal ?_)
  have hd : ((nnDist s.val t.val : ℝ≥0) : ℝ) ≤ (1 / 2) ^ n := by
    rw [coe_nnDist]
    exact h
  have h4 : ((1 / 4 : ℝ)) ^ n = ((1 / 2) ^ n) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [h4, mul_div_assoc]
  gcongr

/-- The ratio `(1/2) (8/7)⁴` of the series of probabilities. -/
private theorem two_pow_mul_quarter_div (n : ℕ) :
    (2 : ℝ) ^ n * ((1 / 4) ^ n / incrementBound n ^ 4) = (2048 / 2401) ^ n := by
  unfold incrementBound
  rw [← pow_mul, mul_comm n 4, pow_mul, ← div_pow, ← mul_pow]
  norm_num

/-- The paths with a large increment between neighbouring points of level `n` below the time
`n`. -/
private noncomputable def badEvent (n : ℕ) : Set (ℝ≥0 → ℝ) :=
  ⋃ k ∈ Finset.range (n * 2 ^ n), largeIncrement n (dyadicPoint n (k + 1)) (dyadicPoint n k)

/-- The paths that have only finitely many levels with a large increment. -/
private noncomputable def goodPaths : Set (ℝ≥0 → ℝ) :=
  {ω | ∀ᶠ n in atTop, ω ∉ badEvent n}

private theorem measurableSet_badEvent (n : ℕ) : MeasurableSet (badEvent n) :=
  Finset.measurableSet_biUnion _ fun _ _ => measurableSet_largeIncrement _ _ _

private theorem measurableSet_goodPaths : MeasurableSet goodPaths := by
  have : goodPaths = ⋃ N : ℕ, ⋂ n ≥ N, (badEvent n)ᶜ := by
    ext ω
    simp [goodPaths, eventually_atTop]
  rw [this]
  exact .iUnion fun N => .iInter fun n => .iInter fun _ => (measurableSet_badEvent n).compl

private theorem dist_dyadicPoint_succ (n k : ℕ) :
    dist (dyadicPoint n (k + 1)) (dyadicPoint n k) = (1 / 2) ^ n := by
  rw [NNReal.dist_eq]
  unfold dyadicPoint
  push_cast
  rw [div_sub_div_same, add_sub_cancel_left, one_div_pow, abs_of_nonneg (by positivity)]

private theorem ae_goodPaths : ∀ᵐ ω ∂preBrownianMeasure, ω ∈ goodPaths := by
  refine ae_eventually_notMem (ne_top_of_le_ne_top
    (b := ∑' n : ℕ, ENNReal.ofReal (48 * exp (1 / 2) * (n * (2048 / 2401) ^ n))) ?_
    (_root_.tsum_le_tsum fun n => ?_))
  · refine Summable.tsum_ofReal_ne_top (Summable.mul_left _ ?_)
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1
      (r := (2048 / 2401 : ℝ)) (by rw [Real.norm_of_nonneg] <;> norm_num)
  · refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ =>
      measure_largeIncrement_le (dist_dyadicPoint_succ n k).le).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [← two_pow_mul_quarter_div n]
    push_cast
    ring

/-- The limit of the dyadic interpolations of the good paths, and `0` for the other paths. -/
private noncomputable def limitPath (t : ℝ≥0) (ω : ℝ≥0 → ℝ) : ℝ :=
  limUnder atTop fun n => goodPaths.indicator (fun ω => dyadicInterpolation ω n t) ω

private theorem tendsto_limitPath {ω : ℝ≥0 → ℝ} (hω : ω ∈ goodPaths) (T : ℝ≥0) :
    TendstoUniformlyOn (fun n t => dyadicInterpolation ω n t) (limitPath · ω) atTop (Icc 0 T) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hω
  obtain ⟨M, hM⟩ := exists_nat_gt T
  set N' := max N M with hN'
  have hstep : ∀ n ≥ N', ∀ t ∈ Icc 0 T,
      |dyadicInterpolation ω (n + 1) t - dyadicInterpolation ω n t| ≤ incrementBound (n + 1) := by
    intro n hn t ht
    refine abs_dyadicInterpolation_succ_sub_le fun j hj => ?_
    have hbad := hN (n + 1) (by omega)
    have hjlt : j < (n + 1) * 2 ^ (n + 1) := by
      have htn : t ≤ (n : ℝ≥0) := ht.2.trans (hM.le.trans (by exact_mod_cast (by omega : M ≤ n)))
      have hfl : ⌊t * 2 ^ n⌋₊ ≤ n * 2 ^ n := by
        refine Nat.floor_le_of_le ?_
        push_cast
        gcongr
      have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have h2 : (n + 1) * 2 ^ (n + 1) = 2 * (n * 2 ^ n) + 2 * 2 ^ n := by ring
      omega
    have : ω ∉ largeIncrement (n + 1) (dyadicPoint (n + 1) (j + 1)) (dyadicPoint (n + 1) j) :=
      fun h => hbad (mem_biUnion (Finset.mem_range.2 hjlt) h)
    exact (not_le.1 this).le
  -- The differences of consecutive interpolations form a summable series.
  have hsum : Summable fun i => incrementBound (i + N' + 1) := by
    have : Summable fun i => incrementBound i :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    exact (summable_nat_add_iff (N' + 1)).2 this
  have hunif := tendstoUniformlyOn_tsum_nat hsum
    (f := fun i t => dyadicInterpolation ω (i + N' + 1) t - dyadicInterpolation ω (i + N') t)
    (s := Icc 0 T) fun i t ht => by
      rw [Real.norm_eq_abs]
      exact hstep _ (by omega) t ht
  set g : ℝ≥0 → ℝ := fun t => dyadicInterpolation ω N' t
    + ∑' i, (dyadicInterpolation ω (i + N' + 1) t - dyadicInterpolation ω (i + N') t) with hg
  have htel : ∀ t n, dyadicInterpolation ω N' t
      + ∑ i ∈ Finset.range n,
        (dyadicInterpolation ω (i + N' + 1) t - dyadicInterpolation ω (i + N') t)
      = dyadicInterpolation ω (n + N') t := by
    intro t n
    have h := Finset.sum_range_sub (fun i => dyadicInterpolation ω (i + N') t) n
    simp only [Nat.add_right_comm _ 1 N', zero_add] at h
    rw [h]
    ring
  have hshift : TendstoUniformlyOn (fun n t => dyadicInterpolation ω (n + N') t) g atTop
      (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
    intro ε hε
    filter_upwards [hunif ε hε] with n hn t ht
    rw [← htel t n, hg, dist_add_left]
    exact hn t ht
  have hfull : TendstoUniformlyOn (fun n t => dyadicInterpolation ω n t) g atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff] at hshift ⊢
    intro ε hε
    have h := (tendsto_sub_atTop_nat N').eventually (hshift ε hε)
    filter_upwards [h, eventually_ge_atTop N'] with n hn hn' t ht
    simpa [Nat.sub_add_cancel hn'] using hn t ht
  refine hfull.congr_right fun t ht => ?_
  have h := hfull.tendsto_at ht
  refine (Tendsto.limUnder_eq (h.congr fun n => ?_)).symm
  rw [indicator_of_mem hω]

private theorem continuous_limitPath (ω : ℝ≥0 → ℝ) : Continuous (limitPath · ω) := by
  by_cases hω : ω ∈ goodPaths
  · refine continuous_iff_continuousAt.2 fun t => ?_
    have hc : ContinuousOn (limitPath · ω) (Icc 0 (t + 1)) :=
      (tendsto_limitPath hω (t + 1)).continuousOn
        (Frequently.of_forall fun n => (continuous_dyadicInterpolation ω n).continuousOn)
    refine hc.continuousAt ?_
    have : Iio (t + 1) ∈ 𝓝 t := Iio_mem_nhds (lt_add_of_pos_right t one_pos)
    exact mem_of_superset this fun s hs => ⟨zero_le, le_of_lt hs⟩
  · have : (limitPath · ω) = fun _ => 0 := by
      funext t
      refine Tendsto.limUnder_eq ?_
      simp [indicator_of_notMem hω]
    rw [this]
    exact continuous_const

private theorem measurable_limitPath (t : ℝ≥0) : Measurable (limitPath t) := by
  have hmeas : ∀ n, Measurable
      (goodPaths.indicator fun ω : ℝ≥0 → ℝ => dyadicInterpolation ω n t) := by
    intro n
    refine Measurable.indicator ?_ measurableSet_goodPaths
    unfold dyadicInterpolation
    fun_prop
  refine measurable_of_tendsto_metrizable hmeas (tendsto_pi_nhds.2 fun ω => ?_)
  refine tendsto_nhds_limUnder ?_
  by_cases hω : ω ∈ goodPaths
  · exact ⟨_, ((tendsto_limitPath hω t).tendsto_at ⟨zero_le, le_rfl⟩).congr fun n => by
      rw [indicator_of_mem hω]⟩
  · exact ⟨0, by simp [indicator_of_notMem hω]⟩

private theorem limitPath_ae_eq (t : ℝ≥0) :
    ∀ᵐ ω ∂preBrownianMeasure, limitPath t ω = ω t := by
  -- At each level, both neighbours of `t` are close to `t` with large probability.
  let E : ℕ → Set (ℝ≥0 → ℝ) := fun n =>
    largeIncrement n (dyadicPoint n ⌊t * 2 ^ n⌋₊) t
      ∪ largeIncrement n (dyadicPoint n (⌊t * 2 ^ n⌋₊ + 1)) t
  have hdist : ∀ n : ℕ, dist (dyadicPoint n ⌊t * 2 ^ n⌋₊) t ≤ (1 / 2) ^ n
      ∧ dist (dyadicPoint n (⌊t * 2 ^ n⌋₊ + 1)) t ≤ (1 / 2) ^ n := by
    intro n
    have h := coe_mul_two_pow_sub_floor_mem t n
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    have key : ∀ x : ℝ, |x - t * 2 ^ n| ≤ 1 → |x / 2 ^ n - t| ≤ (1 / 2) ^ n := by
      intro x hx
      have : x / 2 ^ n - t = (x - t * 2 ^ n) / 2 ^ n := by
        rw [sub_div, mul_div_cancel_right₀ _ h2.ne']
      rw [this, abs_div, abs_of_pos h2, one_div_pow]
      gcongr
    constructor <;> rw [NNReal.dist_eq] <;> unfold dyadicPoint <;> push_cast <;> apply key <;>
      rw [abs_le] <;> constructor <;> linarith [h.1, h.2]
  have hE : ∀ᵐ ω ∂preBrownianMeasure, ∀ᶠ n in atTop, ω ∉ E n := by
    refine ae_eventually_notMem (ne_top_of_le_ne_top
      (b := ∑' n : ℕ, ENNReal.ofReal (96 * exp (1 / 2) * (2048 / 2401) ^ n)) ?_
      (_root_.tsum_le_tsum fun n => ?_))
    · exact Summable.tsum_ofReal_ne_top
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
    · refine (measure_union_le _ _).trans ?_
      refine (add_le_add (measure_largeIncrement_le (hdist n).1)
        (measure_largeIncrement_le (hdist n).2)).trans ?_
      rw [← ENNReal.ofReal_add]
      · refine ENNReal.ofReal_le_ofReal ?_
        have h : (1 / 4) ^ n / incrementBound n ^ 4 ≤ (2048 / 2401 : ℝ) ^ n := by
          rw [← two_pow_mul_quarter_div n]
          exact le_mul_of_one_le_left (div_nonneg (by positivity)
            (by unfold incrementBound; positivity)) (one_le_pow₀ (by norm_num))
        have := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 96 * exp (1 / 2))
        linarith
      all_goals exact mul_nonneg (by positivity) (div_nonneg (by positivity)
        (by unfold incrementBound; positivity))
  filter_upwards [hE, ae_goodPaths] with ω hω hgood
  refine tendsto_nhds_unique
    ((tendsto_limitPath hgood t).tendsto_at ⟨zero_le, le_rfl⟩) ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (7 / 8 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [hω] with n hn
  simp only [E, mem_union, not_or, largeIncrement, mem_ofPred_eq, not_le] at hn
  have h := coe_mul_two_pow_sub_floor_mem t n
  set θ : ℝ := (t : ℝ) * 2 ^ n - ⌊t * 2 ^ n⌋₊ with hθ
  set a := ω (dyadicPoint n ⌊t * 2 ^ n⌋₊)
  set b := ω (dyadicPoint n (⌊t * 2 ^ n⌋₊ + 1))
  have heq : dyadicInterpolation ω n t - ω t = (1 - θ) * (a - ω t) + θ * (b - ω t) := by
    simp only [dyadicInterpolation, ← hθ]
    ring
  have h1θ : 0 ≤ 1 - θ := by linarith [h.2]
  rw [Real.norm_eq_abs, heq]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg h1θ, abs_of_nonneg h.1]
  calc (1 - θ) * |a - ω t| + θ * |b - ω t|
      ≤ (1 - θ) * incrementBound n + θ * incrementBound n :=
        add_le_add (mul_le_mul_of_nonneg_left hn.1.le h1θ) (mul_le_mul_of_nonneg_left hn.2.le h.1)
    _ = (7 / 8) ^ n := by unfold incrementBound; ring

/-- **Brownian motion exists.** It can be chosen to start at `0`, to be continuous for every
outcome, and to be measurable at every time. -/
theorem exists_brownian :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ),
      IsProbabilityMeasure P ∧ IsBrownianReal B P ∧ (∀ t, Measurable (B t))
        ∧ (∀ ω, Continuous (B · ω)) ∧ ∀ ω, B 0 ω = 0 := by
  have hpre := isPreBrownianReal_preBrownianMeasure
  have hae : ∀ t, (fun ω : ℝ≥0 → ℝ => ω t)
      =ᵐ[preBrownianMeasure] fun ω => limitPath t ω - limitPath 0 ω := by
    intro t
    filter_upwards [limitPath_ae_eq t, limitPath_ae_eq 0, hpre.eval_zero_ae_eq_zero] with ω h h0 hz
    rw [h, h0, hz, sub_zero]
  have hcont : ∀ ω : ℝ≥0 → ℝ, Continuous fun t => limitPath t ω - limitPath 0 ω :=
    fun ω => (continuous_limitPath ω).sub continuous_const
  exact ⟨ℝ≥0 → ℝ, inferInstance, preBrownianMeasure, fun t ω => limitPath t ω - limitPath 0 ω,
    inferInstance, { hpre.congr hae with cont := ae_of_all _ hcont },
    fun t => (measurable_limitPath t).sub (measurable_limitPath 0), hcont, fun ω => sub_self _⟩

end PhysicsMath.Mathematics
