module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Convergence of random point sets from their resolvents

The linear combinations of the functions `x ↦ (z - x)⁻¹`, `Im z ≠ 0`, are dense in the continuous
functions vanishing at infinity. So if the averages of these functions over random points converge
in mean square to their integrals against a probability measure `ν`, then so do the averages of
all continuous functions vanishing at infinity, and, if `ν` has no atoms, the fraction of the
points in an interval. Pure mathematics; no physical assumption is used.

## Main definitions
- `resolventFunction z`, `pointAverage x f`

## Main results
- `mem_closure_span_resolventFunction`
- `tendsto_integral_sq_pointAverage`
- `tendsto_integral_sq_fraction`
-/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped Topology ComplexConjugate BoundedContinuousFunction

namespace PhysicsMath.Mathematics

theorem sub_ofReal_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) (x : ℝ) : z - (x : ℂ) ≠ 0 :=
  fun h => by
    apply hz
    have := congrArg Complex.im h
    simpa using this

/-- The function `x ↦ (z - x)⁻¹` for `Im z ≠ 0`. -/
noncomputable def resolventFunction (z : {z : ℂ // z.im ≠ 0}) : ℝ →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => (z.1 - x)⁻¹)
    ((continuous_const.sub Complex.continuous_ofReal).inv₀ (sub_ofReal_ne_zero_of_im_ne_zero z.2))
    |z.1.im|⁻¹ fun x => by
      rw [norm_inv]
      have h : |z.1.im| ≤ ‖z.1 - (x : ℂ)‖ := by
        simpa using Complex.abs_im_le_norm (z.1 - (x : ℂ))
      exact inv_anti₀ (abs_pos.2 z.2) h

@[simp]
theorem resolventFunction_apply (z : {z : ℂ // z.im ≠ 0}) (x : ℝ) :
    resolventFunction z x = (z.1 - x)⁻¹ := rfl

theorem norm_resolventFunction_le (z : {z : ℂ // z.im ≠ 0}) :
    ‖resolventFunction z‖ ≤ |z.1.im|⁻¹ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

private noncomputable abbrev resolventSpan : Submodule ℂ (ℝ →ᵇ ℂ) :=
  (Submodule.span ℂ (range resolventFunction)).topologicalClosure

private theorem resolventFunction_mem (z : {z : ℂ // z.im ≠ 0}) :
    resolventFunction z ∈ resolventSpan :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (mem_range_self z))

private theorem isClosed_resolventSpan : IsClosed (resolventSpan : Set (ℝ →ᵇ ℂ)) :=
  Submodule.isClosed_topologicalClosure _

private theorem mul_resolventFunction_mem_of_ne {z w : {z : ℂ // z.im ≠ 0}} (h : z ≠ w) :
    resolventFunction z * resolventFunction w ∈ resolventSpan := by
  have hzw : w.1 - z.1 ≠ 0 := sub_ne_zero.2 fun e => h (Subtype.ext e.symm)
  have e : resolventFunction z * resolventFunction w
      = (w.1 - z.1)⁻¹ • (resolventFunction z - resolventFunction w) := by
    ext x
    have h1 := sub_ofReal_ne_zero_of_im_ne_zero z.2 x
    have h2 := sub_ofReal_ne_zero_of_im_ne_zero w.2 x
    simp only [mul_apply, smul_apply,
      sub_apply, resolventFunction_apply, smul_eq_mul]
    field_simp
    ring
  rw [e]
  exact resolventSpan.smul_mem _ (resolventSpan.sub_mem (resolventFunction_mem z)
    (resolventFunction_mem w))

private theorem mul_resolventFunction_mem (z w : {z : ℂ // z.im ≠ 0}) :
    resolventFunction z * resolventFunction w ∈ resolventSpan := by
  rcases ne_or_eq z w with h | rfl
  · exact mul_resolventFunction_mem_of_ne h
  set h : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hh
  have hpos : ∀ n, 0 < h n := fun n => by positivity
  set w : ℕ → {z : ℂ // z.im ≠ 0} := fun n => ⟨z.1 + (h n : ℂ), by simpa using z.2⟩ with hw
  have hne : ∀ n, z ≠ w n := fun n e => by
    have := congrArg (fun v : {z : ℂ // z.im ≠ 0} => v.1.re) e
    simp only [hw, Complex.add_re, Complex.ofReal_re] at this
    linarith [hpos n]
  have hlim : Tendsto (fun n => resolventFunction (w n)) atTop (𝓝 (resolventFunction z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun n => h n * (|z.1.im|⁻¹ * |z.1.im|⁻¹)) atTop (𝓝 0) := by
      have := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (|z.1.im|⁻¹ * |z.1.im|⁻¹)
      rwa [zero_mul] at this
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) h0
    have hb : 0 ≤ h n * (|z.1.im|⁻¹ * |z.1.im|⁻¹) := mul_nonneg (hpos n).le (by positivity)
    refine (BoundedContinuousFunction.norm_le hb).2 fun x => ?_
    have h1 := sub_ofReal_ne_zero_of_im_ne_zero z.2 x
    have h2 := sub_ofReal_ne_zero_of_im_ne_zero (w n).2 x
    have e : (resolventFunction (w n) - resolventFunction z) x
        = -(h n : ℂ) * (resolventFunction (w n) x * resolventFunction z x) := by
      simp only [sub_apply, resolventFunction_apply]
      have h3 : (w n).1 = z.1 + (h n : ℂ) := rfl
      rw [h3] at h2 ⊢
      field_simp
      ring
    have him : (w n).1.im = z.1.im := by simp [hw]
    rw [e, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (hpos n).le, norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (norm_nonneg _) (by positivity))
      (hpos n).le
    · refine ((resolventFunction (w n)).norm_coe_le_norm x).trans ?_
      exact him ▸ norm_resolventFunction_le (w n)
    · exact ((resolventFunction z).norm_coe_le_norm x).trans (norm_resolventFunction_le z)
  exact isClosed_resolventSpan.mem_of_tendsto (hlim.const_mul _)
    (.of_forall fun n => mul_resolventFunction_mem_of_ne (hne n))

/-- A closed subspace that contains the images of the resolvent functions under a continuous
linear map contains the image of their closed span. -/
private theorem map_mem_resolventSpan (L : (ℝ →ᵇ ℂ) →L[ℂ] (ℝ →ᵇ ℂ))
    (h : ∀ z, L (resolventFunction z) ∈ resolventSpan) {f : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan) :
    L f ∈ resolventSpan := by
  have hle : resolventSpan ≤ resolventSpan.comap L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
      (isClosed_resolventSpan.preimage L.continuous)
    rintro _ ⟨z, rfl⟩
    exact h z
  exact hle hf

private theorem mul_mem_resolventSpan {f g : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan)
    (hg : g ∈ resolventSpan) : f * g ∈ resolventSpan := by
  have h1 : ∀ z, resolventFunction z * g ∈ resolventSpan := fun z =>
    map_mem_resolventSpan (ContinuousLinearMap.mul ℂ (ℝ →ᵇ ℂ) (resolventFunction z))
      (fun w => mul_resolventFunction_mem z w) hg
  rw [mul_comm]
  exact map_mem_resolventSpan (ContinuousLinearMap.mul ℂ (ℝ →ᵇ ℂ) g)
    (fun z => by
      rw [ContinuousLinearMap.mul_apply', mul_comm]
      exact h1 z) hf

private theorem star_mem_resolventSpan {f : ℝ →ᵇ ℂ} (hf : f ∈ resolventSpan) :
    star f ∈ resolventSpan := by
  have hr : ∀ z, star (resolventFunction z) ∈ resolventSpan := fun z => by
    have hz : (conj z.1).im ≠ 0 := by simpa using z.2
    have e : star (resolventFunction z) = resolventFunction ⟨conj z.1, hz⟩ := by
      ext x
      simp [Complex.conj_ofReal]
    rw [e]
    exact resolventFunction_mem _
  have hle : (resolventSpan : Set (ℝ →ᵇ ℂ)) ⊆ star ⁻¹' (resolventSpan : Set (ℝ →ᵇ ℂ)) := by
    have hspan : (Submodule.span ℂ (range resolventFunction) : Set (ℝ →ᵇ ℂ))
        ⊆ star ⁻¹' (resolventSpan : Set (ℝ →ᵇ ℂ)) := by
      intro g hg
      induction hg using Submodule.span_induction with
      | mem g hg =>
        obtain ⟨z, rfl⟩ := hg
        exact hr z
      | zero => rw [Set.mem_preimage, star_zero]; exact resolventSpan.zero_mem
      | add a b _ _ ha hb =>
        rw [Set.mem_preimage, star_add]
        exact resolventSpan.add_mem ha hb
      | smul c a _ ha =>
        rw [Set.mem_preimage, star_smul]
        exact resolventSpan.smul_mem _ ha
    exact closure_minimal hspan (isClosed_resolventSpan.preimage continuous_star)
  exact hle hf

/-- **The resolvent functions span a dense subspace** of the functions vanishing at infinity. -/
theorem mem_closure_span_resolventFunction (f : ℝ →ᵇ ℂ) (hf : Tendsto f (cocompact ℝ) (𝓝 0)) :
    f ∈ (Submodule.span ℂ (range resolventFunction)).topologicalClosure := by
  have hext : ∀ g : ℝ →ᵇ ℂ, Tendsto g (cocompact ℝ) (𝓝 0) →
      ∃ G : C(OnePoint ℝ, ℂ), G (OnePoint.infty) = 0 ∧ ∀ x : ℝ, G x = g x := fun g hg => by
    have h : Tendsto g.toContinuousMap (coclosedCompact ℝ) (𝓝 0) := by
      rw [coclosedCompact_eq_cocompact]
      exact hg
    exact ⟨OnePoint.continuousMapMk g.toContinuousMap 0 h, rfl, fun _ => rfl⟩
  have hr : ∀ z, Tendsto (resolventFunction z) (cocompact ℝ) (𝓝 0) := fun z => by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h : Tendsto (fun x : ℝ => (‖x‖ - ‖z.1‖)⁻¹) (cocompact ℝ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right _ _ tendsto_norm_cocompact_atTop)
    refine squeeze_zero' (.of_forall fun x => norm_nonneg _) ?_ h
    filter_upwards [tendsto_norm_cocompact_atTop.eventually_gt_atTop ‖z.1‖] with x hx
    rw [resolventFunction_apply, norm_inv]
    refine inv_anti₀ (sub_pos.2 hx) ?_
    have := norm_sub_norm_le (x : ℂ) z.1
    rwa [Complex.norm_real, norm_sub_rev] at this
  choose R hRinf hR using fun z => hext _ (hr z)
  set A := StarAlgebra.adjoin ℂ (range R) with hA
  have hsep : A.SeparatesPoints := by
    have hz : (Complex.I).im ≠ 0 := by simp
    set i : {z : ℂ // z.im ≠ 0} := ⟨Complex.I, hz⟩ with hi
    refine fun p q hpq => ⟨R i, ⟨R i, StarAlgebra.subset_adjoin ℂ _ (mem_range_self i), rfl⟩, ?_⟩
    have h0 : ∀ x : ℝ, R i x ≠ 0 := fun x => by
      rw [hR, resolventFunction_apply]
      exact inv_ne_zero (sub_ofReal_ne_zero_of_im_ne_zero hz x)
    intro h
    induction p using OnePoint.rec with
    | infty =>
      induction q using OnePoint.rec with
      | infty => exact hpq rfl
      | coe y => exact h0 y (h.symm.trans (hRinf i))
    | coe x =>
      induction q using OnePoint.rec with
      | infty => exact h0 x (h.trans (hRinf i))
      | coe y =>
        rw [hR, hR, resolventFunction_apply, resolventFunction_apply, inv_inj, sub_right_inj,
          Complex.ofReal_inj] at h
        exact hpq (congrArg _ h)
  -- every element of the algebra is a constant plus an element of the closed span
  have hdec : ∀ a ∈ A, ∃ c : ℂ, ∃ s ∈ resolventSpan, a OnePoint.infty = c ∧
      ∀ x : ℝ, a x = c + s x := by
    intro a ha
    induction ha using StarAlgebra.adjoin_induction with
    | mem a ha =>
      obtain ⟨z, rfl⟩ := ha
      exact ⟨0, _, resolventFunction_mem z, hRinf z, fun x => by rw [hR, zero_add]⟩
    | algebraMap r => exact ⟨r, 0, zero_mem _, rfl, fun x => (add_zero r).symm⟩
    | add a b _ _ iha ihb =>
      obtain ⟨c, s, hs, hc, h⟩ := iha
      obtain ⟨d, t, ht, hd, h'⟩ := ihb
      refine ⟨c + d, s + t, add_mem hs ht, by rw [add_apply, hc, hd], fun x => ?_⟩
      rw [add_apply, h, h', add_apply]
      ring
    | mul a b _ _ iha ihb =>
      obtain ⟨c, s, hs, hc, h⟩ := iha
      obtain ⟨d, t, ht, hd, h'⟩ := ihb
      refine ⟨c * d, c • t + d • s + s * t, add_mem (add_mem (resolventSpan.smul_mem _ ht)
        (resolventSpan.smul_mem _ hs)) (mul_mem_resolventSpan hs ht),
        by rw [mul_apply, hc, hd], fun x => ?_⟩
      rw [mul_apply, h, h']
      simp only [add_apply, smul_apply,
        mul_apply, smul_eq_mul]
      ring
    | star a _ iha =>
      obtain ⟨c, s, hs, hc, h⟩ := iha
      refine ⟨star c, star s, star_mem_resolventSpan hs, by rw [ContinuousMap.star_apply, hc],
        fun x => ?_⟩
      rw [ContinuousMap.star_apply, h, star_add, BoundedContinuousFunction.star_apply]
  obtain ⟨F, hFinf, hF⟩ := hext f hf
  have hmem : F ∈ closure (A : Set C(OnePoint ℝ, ℂ)) := by
    have h := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
    have : F ∈ A.topologicalClosure := h ▸ StarSubalgebra.mem_top
    exact this
  refine isClosed_resolventSpan.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hmem (ε / 3) (by positivity)
  obtain ⟨c, s, hs, hc, h⟩ := hdec a ha
  refine ⟨s, hs, ?_⟩
  have hpt : ∀ p, dist (F p) (a p) < ε / 3 := fun p =>
    (ContinuousMap.dist_apply_le_dist p).trans_lt hd
  have hcn : ‖c‖ < ε / 3 := by
    have := hpt OnePoint.infty
    rwa [hFinf, hc, dist_zero_left] at this
  have hle : dist f s ≤ 2 * ε / 3 := by
    refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun x => ?_
    have h1 := hpt x
    rw [hF, h] at h1
    have h2 : dist (c + s x) (s x) = ‖c‖ := by rw [dist_eq_norm, add_sub_cancel_right]
    have := dist_triangle (f x) (c + s x) (s x)
    linarith
  linarith

/-! ### Averages over random points -/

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
