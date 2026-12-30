module

public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import PhysicsMath.Mathematics.ResolventDensity

/-!
# Convergence of random point sets from their resolvents

If the averages of the functions `x ↦ (z - x)⁻¹`, `Im z ≠ 0`, over random points converge in mean
square to their integrals against a probability measure `ν`, then so do the averages of all
continuous functions vanishing at infinity, and, if `ν` has no atoms, the fraction of the points
in an interval. Pure mathematics; no physical assumption is used.

## Main definitions
- `pointAverage x f`

## Main results
- `tendsto_integral_sq_pointAverage`
- `tendsto_integral_sq_fraction`
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped Topology BoundedContinuousFunction

namespace PhysicsMath.Mathematics

/-- The average `(1/N) ∑_i f (x_i)` over `N` points. -/
noncomputable def pointAverage {ι : Type*} [Fintype ι] (x : ι → ℝ) (f : ℝ → ℂ) : ℂ :=
  (Fintype.card ι : ℂ)⁻¹ * ∑ i, f (x i)

theorem norm_pointAverage_le {ι : Type*} [Fintype ι] (x : ι → ℝ) (f : ℝ →ᵇ ℂ) :
    ‖pointAverage x f‖ ≤ ‖f‖ := by
  rw [pointAverage, norm_mul, norm_inv, Complex.norm_natCast]
  rcases (Fintype.card ι).eq_zero_or_pos with h | h
  · rw [h]
    simp
  have h' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast h
  rw [inv_mul_le_iff₀ h']
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => f.norm_coe_le_norm (x i)).trans_eq ?_)
  rw [sum_const, card_univ, nsmul_eq_mul]

private theorem pointAverage_add {ι : Type*} [Fintype ι] (x : ι → ℝ) (f g : ℝ → ℂ) :
    pointAverage x (f + g) = pointAverage x f + pointAverage x g := by
  simp only [pointAverage, Pi.add_apply, sum_add_distrib, mul_add]

private theorem pointAverage_smul {ι : Type*} [Fintype ι] (x : ι → ℝ) (c : ℂ) (f : ℝ → ℂ) :
    pointAverage x (c • f) = c * pointAverage x f := by
  simp only [pointAverage, Pi.smul_apply, smul_eq_mul, ← mul_sum]
  ring

private theorem integrable_sq_norm_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Ω → ℂ} (hF : Measurable F) {C : ℝ} (hC : ∀ ω, ‖F ω‖ ≤ C) (c : ℂ) :
    Integrable (fun ω => ‖F ω - c‖ ^ 2) P := by
  refine Integrable.of_bound ((hF.sub_const c).norm.pow_const 2).aestronglyMeasurable
    ((C + ‖c‖) ^ 2) (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _)
    ((norm_sub_le _ _).trans (add_le_add (hC ω) le_rfl)) 2

private theorem sq_norm_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {x : ∀ n, Ω n → ι n → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

/-! ### The functions whose averages converge in mean square -/

variable (P x ν) in
/-- The averages of `f` over the points are measurable and tend in mean square to `∫ f dν`. -/
private def ConvergesInMeanSquare (f : ℝ →ᵇ ℂ) : Prop :=
  (∀ n, Measurable fun ω => pointAverage (x n ω) f) ∧
    Tendsto (fun n => ∫ ω, ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2 ∂P n) atTop (𝓝 0)

private theorem integrable_sq_pointAverage {f : ℝ →ᵇ ℂ} {n : ℕ}
    (hf : Measurable fun ω => pointAverage (x n ω) f) (c : ℂ) :
    Integrable (fun ω => ‖pointAverage (x n ω) f - c‖ ^ 2) (P n) :=
  integrable_sq_norm_sub hf (fun _ => norm_pointAverage_le _ _) c

private theorem integral_sq_pointAverage_add_le {f g : ℝ →ᵇ ℂ} {n : ℕ}
    (hf : Measurable fun ω => pointAverage (x n ω) f)
    (hg : Measurable fun ω => pointAverage (x n ω) g) :
    ∫ ω, ‖pointAverage (x n ω) ⇑(f + g) - ∫ t, (f + g) t ∂ν‖ ^ 2 ∂P n
      ≤ 2 * ∫ ω, ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2 ∂P n
        + 2 * ∫ ω, ‖pointAverage (x n ω) g - ∫ t, g t ∂ν‖ ^ 2 ∂P n := by
  have h : ∀ ω, pointAverage (x n ω) ⇑(f + g) - ∫ t, (f + g) t ∂ν
      = (pointAverage (x n ω) f - ∫ t, f t ∂ν) + (pointAverage (x n ω) g - ∫ t, g t ∂ν) :=
    fun ω => by
      rw [FunLike.coe_add, pointAverage_add]
      simp only [Pi.add_apply]
      rw [integral_add (f.integrable ν) (g.integrable ν)]
      ring
  have hfi := (integrable_sq_pointAverage (P := P) hf (∫ t, f t ∂ν)).const_mul 2
  have hgi := (integrable_sq_pointAverage (P := P) hg (∫ t, g t ∂ν)).const_mul 2
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hfi hgi]
  refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _) (hfi.add hgi)
    (.of_forall fun ω => ?_)
  simp only [h]
  exact sq_norm_add_le _ _

private theorem convergesInMeanSquare_add {f g : ℝ →ᵇ ℂ} (hf : ConvergesInMeanSquare P x ν f)
    (hg : ConvergesInMeanSquare P x ν g) : ConvergesInMeanSquare P x ν (f + g) := by
  refine ⟨fun n => ?_, squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _)
    (fun n => integral_sq_pointAverage_add_le (hf.1 n) (hg.1 n)) ?_⟩
  · simp only [FunLike.coe_add, pointAverage_add]
    exact (hf.1 n).add (hg.1 n)
  · simpa using (hf.2.const_mul 2).add (hg.2.const_mul 2)

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure ν] in
private theorem convergesInMeanSquare_smul (c : ℂ) {f : ℝ →ᵇ ℂ}
    (hf : ConvergesInMeanSquare P x ν f) : ConvergesInMeanSquare P x ν (c • f) := by
  have h : ∀ n ω, pointAverage (x n ω) ⇑(c • f) - ∫ t, (c • f) t ∂ν
      = c * (pointAverage (x n ω) f - ∫ t, f t ∂ν) := fun n ω => by
    rw [FunLike.coe_smul, pointAverage_smul]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, mul_sub]
  refine ⟨fun n => ?_, ?_⟩
  · simp only [FunLike.coe_smul, pointAverage_smul]
    exact (hf.1 n).const_mul c
  · simp only [h, norm_mul, mul_pow, integral_const_mul]
    simpa using hf.2.const_mul (‖c‖ ^ 2)

omit [∀ n, IsProbabilityMeasure (P n)] [IsProbabilityMeasure ν] in
private theorem convergesInMeanSquare_zero : ConvergesInMeanSquare P x ν 0 := by
  have h : ∀ n ω, pointAverage (x n ω) ⇑(0 : ℝ →ᵇ ℂ) = 0 := fun n ω => by
    simp [pointAverage]
  refine ⟨fun n => ?_, ?_⟩
  · simp only [h]
    exact measurable_const
  · have h0 : ∫ t, (0 : ℝ →ᵇ ℂ) t ∂ν = 0 := by simp
    simp only [h, h0, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]
    exact tendsto_const_nhds

private theorem isClosed_convergesInMeanSquare :
    IsClosed {f : ℝ →ᵇ ℂ | ConvergesInMeanSquare P x ν f} := by
  refine isClosed_of_closure_subset fun f hf => ?_
  obtain ⟨u, hu, hlimu⟩ := mem_closure_iff_seq_limit.1 hf
  have hmf : ∀ n, Measurable fun ω => pointAverage (x n ω) f := fun n => by
    refine measurable_of_tendsto_metrizable (fun k => (hu k).1 n)
      (tendsto_pi_nhds.2 fun ω => ?_)
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
    exact ((continuous_eval_const (F := ℝ →ᵇ ℂ) (x n ω i)).tendsto f).comp hlimu
  refine ⟨hmf, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  set δ : ℝ := √(ε / 32) with hδ
  have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlimu δ hδ0
  set g := u k with hg
  have hgQ : ConvergesInMeanSquare P x ν g := hu k
  have hdm : ∀ n, Measurable fun ω => pointAverage (x n ω) ⇑(f - g) := fun n => by
    have h : ∀ ω, pointAverage (x n ω) ⇑(f - g)
        = pointAverage (x n ω) f - pointAverage (x n ω) g := fun ω => by
      simp only [pointAverage, sub_apply, sum_sub_distrib, mul_sub]
    simp only [h]
    exact (hmf n).sub (hgQ.1 n)
  have hn : ‖f - g‖ ≤ δ := by
    rw [← dist_eq_norm, dist_comm]
    exact (hk k le_rfl).le
  -- the averages of `f - g` are uniformly small
  have hsmall : ∀ n, ∫ ω, ‖pointAverage (x n ω) ⇑(f - g) - ∫ t, (f - g) t ∂ν‖ ^ 2 ∂P n
      ≤ (2 * δ) ^ 2 := fun n => by
    have h : ∀ ω, ‖pointAverage (x n ω) ⇑(f - g) - ∫ t, (f - g) t ∂ν‖ ^ 2 ≤ (2 * δ) ^ 2 := by
      intro ω
      refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
      rw [two_mul]
      exact add_le_add ((norm_pointAverage_le _ _).trans hn)
        (((f - g).norm_integral_le_norm ν).trans hn)
    refine (integral_mono (integrable_sq_pointAverage (hdm n) _) (integrable_const _)
      h).trans_eq ?_
    rw [integral_const, probReal_univ, one_smul]
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hgQ.2 (ε / 4) (by positivity)
  refine ⟨N, fun n hn' => ?_⟩
  have h1 := hN n hn'
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1 ⊢
  have h2 := integral_sq_pointAverage_add_le (P := P) (ν := ν) (hgQ.1 n) (hdm n)
  rw [add_sub_cancel] at h2
  have h3 : (2 * δ) ^ 2 = ε / 8 := by
    rw [mul_pow, hδ, Real.sq_sqrt (by positivity)]
    ring
  have h4 := hsmall n
  linarith

/-- **From resolvents to all functions vanishing at infinity.** -/
theorem tendsto_integral_sq_pointAverage
    (hm : ∀ (z : {z : ℂ // z.im ≠ 0}) n,
      Measurable fun ω => pointAverage (x n ω) (resolventFunction z))
    (hlim : ∀ z : {z : ℂ // z.im ≠ 0}, Tendsto (fun n => ∫ ω,
      ‖pointAverage (x n ω) (resolventFunction z) - ∫ t, resolventFunction z t ∂ν‖ ^ 2 ∂P n)
      atTop (𝓝 0))
    {f : ℝ →ᵇ ℂ} (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    (∀ n, Measurable fun ω => pointAverage (x n ω) f) ∧
      Tendsto (fun n => ∫ ω, ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2 ∂P n) atTop (𝓝 0) := by
  set S : Submodule ℂ (ℝ →ᵇ ℂ) :=
    { carrier := {f | ConvergesInMeanSquare P x ν f}
      add_mem' := convergesInMeanSquare_add
      zero_mem' := convergesInMeanSquare_zero
      smul_mem' := fun c _ hf => convergesInMeanSquare_smul c hf } with hS
  have hle : (Submodule.span ℂ (range resolventFunction)).topologicalClosure ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      isClosed_convergesInMeanSquare
    rintro _ ⟨z, rfl⟩
    exact ⟨hm z, hlim z⟩
  exact hle (mem_closure_span_resolventFunction f hf)

/-! ### The fraction of the points in an interval -/

/-- A continuous function that is `1` on `[a, b]` or on a part of it, with slopes `1/δ`. -/
private noncomputable def trapezoid (a b c δ : ℝ) (t : ℝ) : ℝ :=
  max 0 (min 1 (c + min (t - a) (b - t) / δ))

private theorem continuous_trapezoid (a b c δ : ℝ) : Continuous (trapezoid a b c δ) := by
  unfold trapezoid
  fun_prop

private theorem trapezoid_mem_Icc (a b c δ t : ℝ) : trapezoid a b c δ t ∈ Set.Icc 0 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private noncomputable def trapezoidFunction (a b c δ : ℝ) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (trapezoid a b c δ t : ℂ))
    (Complex.continuous_ofReal.comp (continuous_trapezoid a b c δ)) 1 fun t => by
      rw [Complex.norm_real, Real.norm_of_nonneg (trapezoid_mem_Icc a b c δ t).1]
      exact (trapezoid_mem_Icc a b c δ t).2

private theorem tendsto_trapezoidFunction (a b c : ℝ) {δ : ℝ} (hδ : 0 < δ) (hc : c ≤ 1) :
    Tendsto (trapezoidFunction a b c δ) (cocompact ℝ) (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_norm_cocompact_atTop.eventually_ge_atTop (|a| + |b| + 2 * δ)]
    with t ht
  have hm : min (t - a) (b - t) ≤ -δ := by
    have ha := abs_le.1 (le_refl |a|)
    have hb := abs_le.1 (le_refl |b|)
    have h0a := abs_nonneg a
    have h0b := abs_nonneg b
    rcases le_abs.1 (show |a| + |b| + 2 * δ ≤ |t| by simpa [Real.norm_eq_abs] using ht) with h | h
    · exact (min_le_right _ _).trans (by linarith)
    · exact (min_le_left _ _).trans (by linarith)
  have h : c + min (t - a) (b - t) / δ ≤ 0 := by
    have : min (t - a) (b - t) / δ ≤ -1 := by
      rw [div_le_iff₀ hδ]
      linarith
    linarith
  change (0 : ℂ) = (trapezoid a b c δ t : ℂ)
  rw [trapezoid, max_eq_left ((min_le_right _ _).trans h), Complex.ofReal_zero]

/-! The trapezoids with `c = 0` lie below the indicator of `[a, b]`, those with `c = 1` above it,
and both tend to it as `δ → 0`. -/

private theorem min_sub_sub_nonneg_iff {a b t : ℝ} : 0 ≤ min (t - a) (b - t) ↔ t ∈ Set.Icc a b := by
  rw [le_min_iff, sub_nonneg, sub_nonneg, Set.mem_Icc]

private theorem trapezoid_zero_le_indicator (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    trapezoid a b 0 δ t ≤ (Set.Icc a b).indicator 1 t := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [indicator_of_mem ht]
    exact (trapezoid_mem_Icc _ _ _ _ _).2
  · rw [indicator_of_notMem ht]
    have h0 : min (t - a) (b - t) < 0 := not_le.1 fun h => ht (min_sub_sub_nonneg_iff.1 h)
    have : min (t - a) (b - t) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h0.le hδ.le
    rw [trapezoid, max_eq_left ((min_le_right _ _).trans (by rwa [zero_add]))]

private theorem indicator_le_trapezoid_one (a b : ℝ) {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    (Set.Icc a b).indicator 1 t ≤ trapezoid a b 1 δ t := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [indicator_of_mem ht, Pi.one_apply]
    have : 0 ≤ min (t - a) (b - t) / δ := div_nonneg (min_sub_sub_nonneg_iff.2 ht) hδ.le
    rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
  · rw [indicator_of_notMem ht]
    exact (trapezoid_mem_Icc _ _ _ _ _).1

private theorem tendsto_trapezoid_of_neg {a b t : ℝ} (ht : min (t - a) (b - t) < 0) (c : ℝ) :
    Tendsto (fun k : ℕ => trapezoid a b c (1 / ((k : ℝ) + 1)) t) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => -min (t - a) (b - t) * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop
      (neg_pos.2 ht)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_ge_atTop c] with k hk
  rw [trapezoid, div_div_eq_mul_div, div_one, max_eq_left ((min_le_right _ _).trans (by linarith))]

private theorem tendsto_trapezoid_of_pos {a b t : ℝ} (ht : 0 < min (t - a) (b - t)) (c : ℝ) :
    Tendsto (fun k : ℕ => trapezoid a b c (1 / ((k : ℝ) + 1)) t) atTop (𝓝 1) := by
  have h : Tendsto (fun k : ℕ => min (t - a) (b - t) * ((k : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually_ge_atTop (1 - c)] with k hk
  rw [trapezoid, div_div_eq_mul_div, div_one, min_eq_left (by linarith),
    max_eq_right zero_le_one]

private theorem tendsto_trapezoid_one (a b t : ℝ) :
    Tendsto (fun k : ℕ => trapezoid a b 1 (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 ((Set.Icc a b).indicator 1 t)) := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [indicator_of_mem ht, Pi.one_apply]
    refine tendsto_const_nhds.congr fun k => le_antisymm ?_ (trapezoid_mem_Icc _ _ _ _ _).2
    have h := indicator_le_trapezoid_one a b (δ := 1 / ((k : ℝ) + 1)) (by positivity) t
    rwa [indicator_of_mem ht] at h
  · rw [indicator_of_notMem ht]
    exact tendsto_trapezoid_of_neg (not_le.1 fun h => ht (min_sub_sub_nonneg_iff.1 h)) 1

private theorem tendsto_trapezoid_zero {a b t : ℝ} (hta : t ≠ a) (htb : t ≠ b) :
    Tendsto (fun k : ℕ => trapezoid a b 0 (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 ((Set.Icc a b).indicator 1 t)) := by
  by_cases ht : t ∈ Set.Icc a b
  · rw [indicator_of_mem ht, Pi.one_apply]
    exact tendsto_trapezoid_of_pos (lt_min (sub_pos.2 (lt_of_le_of_ne ht.1 hta.symm))
      (sub_pos.2 (lt_of_le_of_ne ht.2 htb))) 0
  · rw [indicator_of_notMem ht]
    exact tendsto_trapezoid_of_neg (not_le.1 fun h => ht (min_sub_sub_nonneg_iff.1 h)) 0

private theorem integrable_trapezoid (μ : Measure ℝ) [IsFiniteMeasure μ] (a b c δ : ℝ) :
    Integrable (trapezoid a b c δ) μ := by
  refine Integrable.of_bound (continuous_trapezoid a b c δ).aestronglyMeasurable 1
    (.of_forall fun s => ?_)
  rw [Real.norm_of_nonneg (trapezoid_mem_Icc a b c δ s).1]
  exact (trapezoid_mem_Icc a b c δ s).2

private theorem tendsto_integral_trapezoid (μ : Measure ℝ) [IsFiniteMeasure μ] {a b c : ℝ}
    (h : ∀ᵐ t ∂μ, Tendsto (fun k : ℕ => trapezoid a b c (1 / ((k : ℝ) + 1)) t) atTop
      (𝓝 ((Set.Icc a b).indicator 1 t))) :
    Tendsto (fun k : ℕ => ∫ t, trapezoid a b c (1 / ((k : ℝ) + 1)) t ∂μ) atTop
      (𝓝 (μ.real (Set.Icc a b))) := by
  rw [← integral_indicator_one measurableSet_Icc]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1)
    (fun k => (continuous_trapezoid a b c _).aestronglyMeasurable) (integrable_const _)
    (fun k => .of_forall fun t => ?_) h
  rw [Real.norm_of_nonneg (trapezoid_mem_Icc a b c _ t).1]
  exact (trapezoid_mem_Icc a b c _ t).2

/-- Random variables `c_n` that lie between `L_{k,n}` and `U_{k,n}` tend in mean square to `s`,
if the bounds tend in mean square to constants `l_k ≤ s ≤ u_k` whose distance tends to zero. -/
private theorem tendsto_integral_sq_sub_of_sandwich {s : ℝ} {c : ∀ n, Ω n → ℝ}
    {L U : ℕ → ∀ n, Ω n → ℝ} {l u : ℕ → ℝ} (hL : ∀ k n ω, L k n ω ≤ c n ω)
    (hU : ∀ k n ω, c n ω ≤ U k n ω) (hl : ∀ k, l k ≤ s) (hu : ∀ k, s ≤ u k)
    (hlu : Tendsto (fun k => u k - l k) atTop (𝓝 0))
    (hLi : ∀ k n, Integrable (fun ω => (L k n ω - l k) ^ 2) (P n))
    (hUi : ∀ k n, Integrable (fun ω => (U k n ω - u k) ^ 2) (P n))
    (hLt : ∀ k, Tendsto (fun n => ∫ ω, (L k n ω - l k) ^ 2 ∂P n) atTop (𝓝 0))
    (hUt : ∀ k, Tendsto (fun n => ∫ ω, (U k n ω - u k) ^ 2 ∂P n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (c n ω - s) ^ 2 ∂P n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlu (√(ε / 6)) (Real.sqrt_pos.2 (by positivity))
  have hgk : (u k - l k) ^ 2 < ε / 6 := by
    have h := hk k le_rfl
    rw [Real.dist_0_eq_abs] at h
    have h2 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at h2
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hUt k) (ε / 12) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hLt k) (ε / 12) (by positivity)
  refine ⟨max N1 N0, fun n hn => ?_⟩
  have h1 := hN1 n (le_of_max_le_left hn)
  have h0 := hN0 n (le_of_max_le_right hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1 h0 ⊢
  have hpt : ∀ ω, (c n ω - s) ^ 2
      ≤ 3 * (U k n ω - u k) ^ 2 + 3 * (L k n ω - l k) ^ 2 + 3 * (u k - l k) ^ 2 := by
    intro ω
    set p := U k n ω - u k with hp
    set q := L k n ω - l k with hq
    have habs : |c n ω - s| ≤ |p| + |q| + (u k - l k) := by
      have hp1 := le_abs_self p
      have hq1 := neg_le_abs q
      have hp0 := abs_nonneg p
      have hq0 := abs_nonneg q
      rw [abs_le]
      constructor <;> linarith [hL k n ω, hU k n ω, hl k, hu k]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h2
    refine h2.trans ?_
    rw [← sq_abs p, ← sq_abs q]
    nlinarith [sq_nonneg (|p| - |q|), sq_nonneg (|p| - (u k - l k)),
      sq_nonneg (|q| - (u k - l k))]
  have hUV : Integrable (fun ω => 3 * (U k n ω - u k) ^ 2 + 3 * (L k n ω - l k) ^ 2) (P n) :=
    ((hUi k n).const_mul 3).add ((hLi k n).const_mul 3)
  have h := integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
    (hUV.add (integrable_const _)) (.of_forall hpt)
  simp only [Pi.add_apply] at h
  rw [integral_add hUV (integrable_const _),
    integral_add ((hUi k n).const_mul 3) ((hLi k n).const_mul 3),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at h
  linarith

open scoped Classical in
/-- **The fraction of the points in an interval** tends in mean square to its `ν`-measure. -/
theorem tendsto_integral_sq_fraction [NullSingletonClass ν]
    (hm : ∀ (z : {z : ℂ // z.im ≠ 0}) n,
      Measurable fun ω => pointAverage (x n ω) (resolventFunction z))
    (hlim : ∀ z : {z : ℂ // z.im ≠ 0}, Tendsto (fun n => ∫ ω,
      ‖pointAverage (x n ω) (resolventFunction z) - ∫ t, resolventFunction z t ∂ν‖ ^ 2 ∂P n)
      atTop (𝓝 0))
    (a b : ℝ) :
    Tendsto (fun n => ∫ ω, ((#{i | x n ω i ∈ Set.Icc a b} : ℝ) / Fintype.card (ι n)
      - ν.real (Set.Icc a b)) ^ 2 ∂P n) atTop (𝓝 0) := by
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => by positivity
  set A : ∀ n, Ω n → (ℝ → ℝ) → ℝ := fun n ω f => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (x n ω i)
    with hA
  have hAC : ∀ (e δ' : ℝ) n ω, pointAverage (x n ω) (trapezoidFunction a b e δ')
      = (A n ω (trapezoid a b e δ') : ℂ) := fun e δ' n ω => by
    simp only [pointAverage, hA, trapezoidFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  -- the averages of the trapezoids converge in mean square
  have hQ := fun (e : ℝ) (he : e ≤ 1) k => tendsto_integral_sq_pointAverage hm hlim
    (tendsto_trapezoidFunction a b e (hδ0 k) he)
  have hsq : ∀ (e δ' : ℝ) n ω,
      ‖pointAverage (x n ω) (trapezoidFunction a b e δ')
          - ∫ t, trapezoidFunction a b e δ' t ∂ν‖ ^ 2
        = (A n ω (trapezoid a b e δ') - ∫ t, trapezoid a b e δ' t ∂ν) ^ 2 := fun e δ' n ω => by
    have hI : ∫ t, trapezoidFunction a b e δ' t ∂ν
        = ((∫ t, trapezoid a b e δ' t ∂ν : ℝ) : ℂ) := integral_complex_ofReal
    rw [hAC, hI, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint : ∀ (e : ℝ), e ≤ 1 → ∀ k n, Integrable
      (fun ω => (A n ω (trapezoid a b e (δ k)) - ∫ t, trapezoid a b e (δ k) t ∂ν) ^ 2)
      (P n) := fun e he k n => by
    simp only [← hsq]
    exact integrable_sq_pointAverage ((hQ e he k).1 n) _
  have htend : ∀ (e : ℝ), e ≤ 1 → ∀ k, Tendsto (fun n => ∫ ω,
      (A n ω (trapezoid a b e (δ k)) - ∫ t, trapezoid a b e (δ k) t ∂ν) ^ 2 ∂P n)
      atTop (𝓝 0) := fun e he k => by
    simp only [← hsq]
    exact (hQ e he k).2
  -- the fraction of the points lies between the two averages
  have he : ∀ n ω, (#{i | x n ω i ∈ Set.Icc a b} : ℝ) / Fintype.card (ι n)
      = A n ω ((Set.Icc a b).indicator 1) := fun n ω => by
    simp only [hA, indicator_apply, Pi.one_apply, sum_boole, div_eq_inv_mul]
  have hAle : ∀ {f g : ℝ → ℝ}, (∀ t, f t ≤ g t) → ∀ n ω, A n ω f ≤ A n ω g := fun h n ω =>
    mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h _) (by positivity)
  have hi : Integrable ((Set.Icc a b).indicator (1 : ℝ → ℝ)) ν :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Icc
  have hne : ∀ s : ℝ, ∀ᵐ t ∂ν, t ≠ s := fun s => by
    rw [ae_iff]
    simp
  refine tendsto_integral_sq_sub_of_sandwich
    (L := fun k n ω => A n ω (trapezoid a b 0 (δ k)))
    (U := fun k n ω => A n ω (trapezoid a b 1 (δ k)))
    (l := fun k => ∫ t, trapezoid a b 0 (δ k) t ∂ν)
    (u := fun k => ∫ t, trapezoid a b 1 (δ k) t ∂ν)
    (fun k n ω => ?_) (fun k n ω => ?_) (fun k => ?_) (fun k => ?_) ?_
    (hint 0 zero_le_one) (hint 1 le_rfl) (htend 0 zero_le_one) (htend 1 le_rfl)
  · rw [he]
    exact hAle (trapezoid_zero_le_indicator a b (hδ0 k)) n ω
  · rw [he]
    exact hAle (indicator_le_trapezoid_one a b (hδ0 k)) n ω
  · rw [← integral_indicator_one measurableSet_Icc]
    exact integral_mono (integrable_trapezoid _ _ _ _ _) hi
      (trapezoid_zero_le_indicator a b (hδ0 k))
  · rw [← integral_indicator_one measurableSet_Icc]
    exact integral_mono hi (integrable_trapezoid _ _ _ _ _)
      (indicator_le_trapezoid_one a b (hδ0 k))
  · have hhi := tendsto_integral_trapezoid ν (a := a) (b := b) (c := 1)
      (.of_forall (tendsto_trapezoid_one a b))
    have hlo := tendsto_integral_trapezoid ν (a := a) (b := b) (c := 0) (by
      filter_upwards [hne a, hne b] with t h1 h2
      exact tendsto_trapezoid_zero h1 h2)
    have h := hhi.sub hlo
    rwa [sub_self] at h

end PhysicsMath.Mathematics
