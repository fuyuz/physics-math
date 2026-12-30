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

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (P n)] {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
  {x : ∀ n, Ω n → ι n → ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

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
  set Q : (ℝ →ᵇ ℂ) → Prop := fun f => (∀ n, Measurable fun ω => pointAverage (x n ω) f) ∧
    Tendsto (fun n => ∫ ω, ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2 ∂P n) atTop (𝓝 0) with hQ
  have hint : ∀ f : ℝ →ᵇ ℂ, (∀ n, Measurable fun ω => pointAverage (x n ω) f) → ∀ n,
      Integrable (fun ω => ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2) (P n) := fun f h n =>
    integrable_sq_norm_sub (h n) (fun ω => norm_pointAverage_le _ _) _
  have hsq : ∀ a b : ℂ, ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := fun a b => by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans ?_
    nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
  have hsum : ∀ f g : ℝ →ᵇ ℂ, (∀ n, Measurable fun ω => pointAverage (x n ω) f) →
      (∀ n, Measurable fun ω => pointAverage (x n ω) g) → ∀ n,
      ∫ ω, ‖pointAverage (x n ω) ⇑(f + g) - ∫ t, (f + g) t ∂ν‖ ^ 2 ∂P n
        ≤ 2 * ∫ ω, ‖pointAverage (x n ω) f - ∫ t, f t ∂ν‖ ^ 2 ∂P n
          + 2 * ∫ ω, ‖pointAverage (x n ω) g - ∫ t, g t ∂ν‖ ^ 2 ∂P n := by
    intro f g hf hg n
    have h : ∀ ω, pointAverage (x n ω) ⇑(f + g) - ∫ t, (f + g) t ∂ν
        = (pointAverage (x n ω) f - ∫ t, f t ∂ν) + (pointAverage (x n ω) g - ∫ t, g t ∂ν) :=
      fun ω => by
        rw [FunLike.coe_add, pointAverage_add]
        simp only [Pi.add_apply]
        rw [integral_add (f.integrable ν) (g.integrable ν)]
        ring
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint f hf n).const_mul 2) ((hint g hg n).const_mul 2)]
    refine integral_mono_of_nonneg (.of_forall fun ω => sq_nonneg _)
      (((hint f hf n).const_mul 2).add ((hint g hg n).const_mul 2)) (.of_forall fun ω => ?_)
    simp only [h]
    exact hsq _ _
  have hadd : ∀ f g, Q f → Q g → Q (f + g) := by
    intro f g hf hg
    have hm' : ∀ n, Measurable fun ω => pointAverage (x n ω) ⇑(f + g) := fun n => by
      simp only [FunLike.coe_add, pointAverage_add]
      exact (hf.1 n).add (hg.1 n)
    refine ⟨hm', squeeze_zero (fun n => integral_nonneg fun ω => sq_nonneg _)
      (hsum f g hf.1 hg.1) ?_⟩
    simpa using (hf.2.const_mul 2).add (hg.2.const_mul 2)
  have hsmul : ∀ (c : ℂ) f, Q f → Q (c • f) := by
    intro c f hf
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
  have hzero : Q 0 := by
    have h : ∀ n ω, pointAverage (x n ω) ⇑(0 : ℝ →ᵇ ℂ) = 0 := fun n ω => by
      simp [pointAverage]
    refine ⟨fun n => ?_, ?_⟩
    · simp only [h]
      exact measurable_const
    · have h0 : ∫ t, (0 : ℝ →ᵇ ℂ) t ∂ν = 0 := by simp
      simp only [h, h0, sub_self, norm_zero, zero_pow two_ne_zero, integral_zero]
      exact tendsto_const_nhds
  set S : Submodule ℂ (ℝ →ᵇ ℂ) :=
    { carrier := {f | Q f}
      add_mem' := fun hf hg => hadd _ _ hf hg
      zero_mem' := hzero
      smul_mem' := fun c f hf => hsmul c f hf } with hS
  have hclosed : IsClosed (S : Set (ℝ →ᵇ ℂ)) := by
    refine isClosed_of_closure_subset fun f hf => ?_
    obtain ⟨u, hu, hlimu⟩ := mem_closure_iff_seq_limit.1 hf
    have hmf : ∀ n, Measurable fun ω => pointAverage (x n ω) f := fun n => by
      refine measurable_of_tendsto_metrizable (fun k => (hu k).1 n)
        (tendsto_pi_nhds.2 fun ω => ?_)
      refine Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => ?_)
      exact ((continuous_eval_const (F := ℝ →ᵇ ℂ) (x n ω i)).tendsto f).comp
        hlimu
    refine ⟨hmf, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
    set δ : ℝ := √(ε / 32) with hδ
    have hδ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
    obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hlimu δ hδ0
    set g := u k with hg
    have hgQ : Q g := hu k
    have hdm : ∀ n, Measurable fun ω => pointAverage (x n ω) ⇑(f - g) := fun n => by
      have h : ∀ ω, pointAverage (x n ω) ⇑(f - g)
          = pointAverage (x n ω) f - pointAverage (x n ω) g := fun ω => by
        simp only [pointAverage, sub_apply, sum_sub_distrib, mul_sub]
      simp only [h]
      exact (hmf n).sub (hgQ.1 n)
    have hn : ‖f - g‖ ≤ δ := by
      rw [← dist_eq_norm, dist_comm]
      exact (hk k le_rfl).le
    have hsmall : ∀ n, ∫ ω, ‖pointAverage (x n ω) ⇑(f - g) - ∫ t, (f - g) t ∂ν‖ ^ 2 ∂P n
        ≤ (2 * δ) ^ 2 := fun n => by
      have h : ∀ ω, ‖pointAverage (x n ω) ⇑(f - g) - ∫ t, (f - g) t ∂ν‖ ^ 2 ≤ (2 * δ) ^ 2 := by
        intro ω
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans ?_) 2
        rw [two_mul]
        exact add_le_add ((norm_pointAverage_le _ _).trans hn)
          (((f - g).norm_integral_le_norm ν).trans hn)
      refine (integral_mono (hint _ hdm n) (integrable_const _) h).trans_eq ?_
      rw [integral_const, probReal_univ, one_smul]
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hgQ.2 (ε / 4) (by positivity)
    refine ⟨N, fun n hn' => ?_⟩
    have h1 := hN n hn'
    rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1 ⊢
    have h2 := hsum g (f - g) hgQ.1 hdm n
    rw [add_sub_cancel] at h2
    have h3 : (2 * δ) ^ 2 = ε / 8 := by
      rw [mul_pow, hδ, Real.sq_sqrt (by positivity)]
      ring
    have h4 := hsmall n
    linarith
  have hres : ∀ z, Q (resolventFunction z) := fun z => ⟨hm z, hlim z⟩
  have hle : (Submodule.span ℂ (range resolventFunction)).topologicalClosure ≤ S := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed
    rintro _ ⟨z, rfl⟩
    exact hres z
  exact hle (mem_closure_span_resolventFunction f hf)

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
  set c : ∀ n, Ω n → ℝ := fun n ω => (#{i | x n ω i ∈ Set.Icc a b} : ℝ) / Fintype.card (ι n) with hc
  set A : ∀ n, Ω n → (ℝ → ℝ) → ℝ := fun n ω f => (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, f (x n ω i)
    with hA
  have hAC : ∀ (e δ : ℝ) n ω, pointAverage (x n ω) (trapezoidFunction a b e δ)
      = (A n ω (trapezoid a b e δ) : ℂ) := fun e δ n ω => by
    simp only [pointAverage, hA, trapezoidFunction,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, Complex.ofReal_mul,
      Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum]
  have hIC : ∀ e δ : ℝ, ∫ t, trapezoidFunction a b e δ t ∂ν
      = ((∫ t, trapezoid a b e δ t ∂ν : ℝ) : ℂ) := fun e δ => integral_complex_ofReal
  -- the trapezoids tend to the indicators of the closed and of the open interval
  set δ : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1) with hδ
  have hδ0 : ∀ k, 0 < δ k := fun k => by positivity
  have hdiv : ∀ m : ℝ, 0 < m → Tendsto (fun k => m / δ k) atTop atTop := fun m hm0 => by
    have h : (fun k => m / δ k) = fun k : ℕ => m * ((k : ℝ) + 1) := by
      funext k
      rw [hδ, div_div_eq_mul_div, div_one]
    rw [h]
    exact (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).const_mul_atTop hm0
  have hbot : ∀ m : ℝ, m < 0 → Tendsto (fun k => m / δ k) atTop atBot := fun m hm0 => by
    have h := tendsto_neg_atTop_atBot.comp (hdiv (-m) (neg_pos.2 hm0))
    refine h.congr fun k => ?_
    rw [Function.comp_apply, neg_div, neg_neg]
  have hzero : ∀ (e : ℝ) (t : ℝ), min (t - a) (b - t) < 0 →
      Tendsto (fun k => trapezoid a b e (δ k) t) atTop (𝓝 0) := fun e t ht => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hbot _ ht).eventually_le_atBot (-e)] with k hk
    rw [trapezoid, max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hone : ∀ (e : ℝ) (t : ℝ), 0 < min (t - a) (b - t) →
      Tendsto (fun k => trapezoid a b e (δ k) t) atTop (𝓝 1) := fun e t ht => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hdiv _ ht).eventually_ge_atTop (1 - e)] with k hk
    rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
  have hmin : ∀ t, t ∈ Set.Icc a b ↔ 0 ≤ min (t - a) (b - t) := fun t => by
    rw [le_min_iff, sub_nonneg, sub_nonneg, Set.mem_Icc]
  have hhi : ∀ t, Tendsto (fun k => trapezoid a b 1 (δ k) t) atTop
      (𝓝 ((Set.Icc a b).indicator 1 t)) := fun t => by
    by_cases ht : t ∈ Set.Icc a b
    · rw [indicator_of_mem ht, Pi.one_apply]
      have h0 := (hmin t).1 ht
      refine tendsto_const_nhds.congr fun k => ?_
      have : 0 ≤ min (t - a) (b - t) / δ k := div_nonneg h0 (hδ0 k).le
      rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
    · rw [indicator_of_notMem ht]
      exact hzero 1 t (not_le.1 fun h => ht ((hmin t).2 h))
  have hlo : ∀ t, t ≠ a → t ≠ b → Tendsto (fun k => trapezoid a b 0 (δ k) t) atTop
      (𝓝 ((Set.Icc a b).indicator 1 t)) := fun t hta htb => by
    by_cases ht : t ∈ Set.Icc a b
    · rw [indicator_of_mem ht, Pi.one_apply]
      exact hone 0 t (lt_min (sub_pos.2 (lt_of_le_of_ne ht.1 hta.symm))
        (sub_pos.2 (lt_of_le_of_ne ht.2 htb)))
    · rw [indicator_of_notMem ht]
      exact hzero 0 t (not_le.1 fun h => ht ((hmin t).2 h))
  have hdct : ∀ e : ℝ, (∀ᵐ t ∂ν, Tendsto (fun k => trapezoid a b e (δ k) t) atTop
        (𝓝 ((Set.Icc a b).indicator 1 t))) →
      Tendsto (fun k => ∫ t, trapezoid a b e (δ k) t ∂ν) atTop (𝓝 (ν.real (Set.Icc a b))) := by
    intro e h
    rw [← integral_indicator_one measurableSet_Icc]
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (continuous_trapezoid a b e (δ k)).aestronglyMeasurable) (integrable_const _)
      (fun k => .of_forall fun t => ?_) h
    rw [Real.norm_of_nonneg (trapezoid_mem_Icc a b e (δ k) t).1]
    exact (trapezoid_mem_Icc a b e (δ k) t).2
  have hIhi := hdct 1 (.of_forall hhi)
  have hIlo := hdct 0 (by
    have h : ∀ s : ℝ, ∀ᵐ t ∂ν, t ≠ s := fun s => by
      rw [ae_iff]
      simp
    filter_upwards [h a, h b] with t h1 h2
    exact hlo t h1 h2)
  -- the fraction of the points lies between the two averages
  have hsand : ∀ k n ω, A n ω (trapezoid a b 0 (δ k)) ≤ c n ω ∧
      c n ω ≤ A n ω (trapezoid a b 1 (δ k)) := by
    intro k n ω
    have he : c n ω = (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (Set.Icc a b).indicator 1 (x n ω i) := by
      simp only [hc, indicator_apply, Pi.one_apply, sum_boole, div_eq_inv_mul]
    rw [he]
    refine ⟨mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity),
      mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity)⟩
    · by_cases ht : x n ω i ∈ Set.Icc a b
      · rw [indicator_of_mem ht]
        exact (trapezoid_mem_Icc _ _ _ _ _).2
      · rw [indicator_of_notMem ht]
        have h0 : min (x n ω i - a) (b - x n ω i) < 0 := not_le.1 fun h => ht ((hmin _).2 h)
        have : min (x n ω i - a) (b - x n ω i) / δ k ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0.le (hδ0 k).le
        rw [trapezoid, max_eq_left ((min_le_right _ _).trans (by rwa [zero_add]))]
    · by_cases ht : x n ω i ∈ Set.Icc a b
      · rw [indicator_of_mem ht, Pi.one_apply]
        have : 0 ≤ min (x n ω i - a) (b - x n ω i) / δ k :=
          div_nonneg ((hmin _).1 ht) (hδ0 k).le
        rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
      · rw [indicator_of_notMem ht]
        exact (trapezoid_mem_Icc _ _ _ _ _).1
  have hQ := fun (e : ℝ) (he : e ≤ 1) k => tendsto_integral_sq_pointAverage hm hlim
    (tendsto_trapezoidFunction a b e (hδ0 k) he)
  have hAm : ∀ (e : ℝ), e ≤ 1 → ∀ k n, Measurable fun ω => A n ω (trapezoid a b e (δ k)) := by
    intro e he k n
    have h := Complex.measurable_re.comp ((hQ e he k).1 n)
    simpa only [Function.comp_def, hAC, Complex.ofReal_re] using h
  have hcm : ∀ n, Measurable (c n) := fun n => by
    refine measurable_of_tendsto_metrizable (fun k => hAm 1 le_rfl k n)
      (tendsto_pi_nhds.2 fun ω => ?_)
    have he : c n ω = (Fintype.card (ι n) : ℝ)⁻¹ * ∑ i, (Set.Icc a b).indicator 1 (x n ω i) := by
      simp only [hc, indicator_apply, Pi.one_apply, sum_boole, div_eq_inv_mul]
    rw [he]
    exact Tendsto.const_mul _ (tendsto_finsetSum _ fun i _ => hhi _)
  have hAb : ∀ (e δ' : ℝ) n ω, |A n ω (trapezoid a b e δ')| ≤ 1 := fun e δ' n ω => by
    have h := norm_pointAverage_le (x n ω) (trapezoidFunction a b e δ')
    rw [hAC, Complex.norm_real, Real.norm_eq_abs] at h
    exact h.trans (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _)
  have hint : ∀ (F : ∀ n, Ω n → ℝ), (∀ n, Measurable (F n)) → (∀ n ω, |F n ω| ≤ 1) →
      ∀ (s : ℝ) n, Integrable (fun ω => (F n ω - s) ^ 2) (P n) := fun F hF hb s n => by
    refine Integrable.of_bound ((hF n).sub_const s |>.pow_const 2).aestronglyMeasurable
      ((1 + |s|) ^ 2) (.of_forall fun ω => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hb n ω) le_rfl)) 2
  have hcb : ∀ n ω, |c n ω| ≤ 1 := fun n ω => by
    have h := hsand 0 n ω
    rw [abs_le]
    exact ⟨(abs_le.1 (hAb 0 _ n ω)).1.trans h.1, h.2.trans (abs_le.1 (hAb 1 _ n ω)).2⟩
  have hsqlim : ∀ (e : ℝ), e ≤ 1 → ∀ k, Tendsto (fun n => ∫ ω,
      (A n ω (trapezoid a b e (δ k)) - ∫ t, trapezoid a b e (δ k) t ∂ν) ^ 2 ∂P n)
      atTop (𝓝 0) := fun e he k => by
    refine (hQ e he k).2.congr fun n => integral_congr_ae (.of_forall fun ω => ?_)
    simp only [hAC, hIC, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hgap : Tendsto (fun k => (∫ t, trapezoid a b 1 (δ k) t ∂ν)
      - ∫ t, trapezoid a b 0 (δ k) t ∂ν) atTop (𝓝 0) := by
    simpa using hIhi.sub hIlo
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.1 hgap (√(ε / 6)) (Real.sqrt_pos.2 (by positivity))
  set Ih := ∫ t, trapezoid a b 1 (δ k) t ∂ν with hIh
  set Il := ∫ t, trapezoid a b 0 (δ k) t ∂ν with hIl
  have hint1 : ∀ (e : ℝ), e ≤ 1 → ∀ t : ℝ,
      Integrable (trapezoid a b e t) ν := fun e _ t => by
    refine Integrable.of_bound (continuous_trapezoid a b e t).aestronglyMeasurable 1
      (.of_forall fun s => ?_)
    rw [Real.norm_of_nonneg (trapezoid_mem_Icc a b e t s).1]
    exact (trapezoid_mem_Icc a b e t s).2
  have hbetween : Il ≤ ν.real (Set.Icc a b) ∧ ν.real (Set.Icc a b) ≤ Ih := by
    rw [← integral_indicator_one measurableSet_Icc]
    have hi : Integrable ((Set.Icc a b).indicator (1 : ℝ → ℝ)) ν :=
      (integrable_const (1 : ℝ)).indicator measurableSet_Icc
    refine ⟨integral_mono (hint1 0 zero_le_one _) hi fun t => ?_,
      integral_mono hi (hint1 1 le_rfl _) fun t => ?_⟩
    · by_cases ht : t ∈ Set.Icc a b
      · rw [indicator_of_mem ht]
        exact (trapezoid_mem_Icc _ _ _ _ _).2
      · rw [indicator_of_notMem ht]
        have h0 : min (t - a) (b - t) < 0 := not_le.1 fun h => ht ((hmin _).2 h)
        have : min (t - a) (b - t) / δ k ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg h0.le (hδ0 k).le
        rw [trapezoid, max_eq_left ((min_le_right _ _).trans (by rwa [zero_add]))]
    · by_cases ht : t ∈ Set.Icc a b
      · rw [indicator_of_mem ht, Pi.one_apply]
        have : 0 ≤ min (t - a) (b - t) / δ k := div_nonneg ((hmin _).1 ht) (hδ0 k).le
        rw [trapezoid, min_eq_left (by linarith), max_eq_right zero_le_one]
      · rw [indicator_of_notMem ht]
        exact (trapezoid_mem_Icc _ _ _ _ _).1
  have hgk : (Ih - Il) ^ 2 < ε / 6 := by
    have h := hk k le_rfl
    rw [Real.dist_0_eq_abs] at h
    have h2 := pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
    rwa [sq_abs, Real.sq_sqrt (by positivity)] at h2
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.1 (hsqlim 1 le_rfl k) (ε / 12) (by positivity)
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.1 (hsqlim 0 zero_le_one k) (ε / 12) (by positivity)
  refine ⟨max N1 N0, fun n hn => ?_⟩
  have h1 := hN1 n (le_of_max_le_left hn)
  have h0 := hN0 n (le_of_max_le_right hn)
  rw [Real.dist_0_eq_abs, abs_of_nonneg (integral_nonneg fun ω => sq_nonneg _)] at h1 h0 ⊢
  set U : Ω n → ℝ := fun ω => (A n ω (trapezoid a b 1 (δ k)) - Ih) ^ 2 with hU
  set V : Ω n → ℝ := fun ω => (A n ω (trapezoid a b 0 (δ k)) - Il) ^ 2 with hV
  have hUi : Integrable U (P n) :=
    hint (fun n ω => A n ω (trapezoid a b 1 (δ k))) (hAm 1 le_rfl k)
      (fun n ω => hAb _ _ n ω) Ih n
  have hVi : Integrable V (P n) :=
    hint (fun n ω => A n ω (trapezoid a b 0 (δ k))) (hAm 0 zero_le_one k)
      (fun n ω => hAb _ _ n ω) Il n
  have hpt : ∀ ω, (c n ω - ν.real (Set.Icc a b)) ^ 2 ≤ 3 * U ω + 3 * V ω + 3 * (Ih - Il) ^ 2 := by
    intro ω
    have hs := hsand k n ω
    set p := A n ω (trapezoid a b 1 (δ k)) - Ih with hp
    set q := A n ω (trapezoid a b 0 (δ k)) - Il with hq
    have habs : |c n ω - ν.real (Set.Icc a b)| ≤ |p| + |q| + (Ih - Il) := by
      have hp1 := le_abs_self p
      have hq1 := neg_le_abs q
      have hp0 := abs_nonneg p
      have hq0 := abs_nonneg q
      rw [abs_le]
      constructor <;> linarith [hs.1, hs.2, hbetween.1, hbetween.2]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs] at h2
    refine h2.trans ?_
    simp only [hU, hV, ← hp, ← hq]
    rw [← sq_abs p, ← sq_abs q]
    nlinarith [sq_nonneg (|p| - |q|), sq_nonneg (|p| - (Ih - Il)), sq_nonneg (|q| - (Ih - Il))]
  have hRi : Integrable (fun ω => 3 * U ω + 3 * V ω + 3 * (Ih - Il) ^ 2) (P n) :=
    ((hUi.const_mul 3).add (hVi.const_mul 3)).add (integrable_const _)
  have h := integral_mono (hint c hcm hcb _ n) hRi hpt
  have hUV : Integrable (fun ω => 3 * U ω + 3 * V ω) (P n) :=
    (hUi.const_mul 3).add (hVi.const_mul 3)
  rw [integral_add hUV (integrable_const _), integral_add (hUi.const_mul 3) (hVi.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul] at h
  linarith

end PhysicsMath.Mathematics
