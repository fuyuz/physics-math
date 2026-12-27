module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Linear identities between integrals

A linear identity `∑ j, c j ∫ f h_j dμ_j = 0` between integrals against finitely many finite
measures, which holds for all indicator functions `f`, or for all continuous functions `f` with
compact support, holds for all bounded measurable functions `f`. Pure mathematics; no physical
assumption is used.

## Main definitions
- `IsBddMeasurable f`: `f` is measurable and bounded

## Main results
- `sum_integral_eq_zero_of_indicator`
- `sum_integral_indicator_eq_zero_of_compactSupport`
-/

@[expose] public section

open MeasureTheory Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {α : Type*} [MeasurableSpace α]

/-- A bounded measurable complex function. -/
structure IsBddMeasurable (f : α → ℂ) : Prop where
  /-- The function is measurable. -/
  measurable : Measurable f
  /-- The function is bounded. -/
  bound : ∃ C, ∀ x, ‖f x‖ ≤ C

namespace IsBddMeasurable

variable {f g : α → ℂ}

/-- A nonnegative bound. -/
theorem exists_nonneg_bound (hf : IsBddMeasurable f) : ∃ C, 0 ≤ C ∧ ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨max C 0, le_max_right _ _, fun x => (hC x).trans (le_max_left _ _)⟩

/-- Constants are bounded measurable. -/
theorem const (c : ℂ) : IsBddMeasurable (fun _ : α => c) :=
  ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

/-- The function `1`. -/
theorem one : IsBddMeasurable (1 : α → ℂ) := const 1

/-- The function `0`. -/
theorem zero : IsBddMeasurable (0 : α → ℂ) := const 0

/-- Sums. -/
theorem add (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) : IsBddMeasurable (f + g) := by
  obtain ⟨C, hC⟩ := hf.bound
  obtain ⟨D, hD⟩ := hg.bound
  exact ⟨hf.measurable.add hg.measurable, C + D,
    fun x => (norm_add_le _ _).trans (add_le_add (hC x) (hD x))⟩

/-- Products. -/
theorem mul (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) : IsBddMeasurable (f * g) := by
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound
  obtain ⟨D, hD⟩ := hg.bound
  refine ⟨hf.measurable.mul hg.measurable, C * D, fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (hC x) (hD x) (norm_nonneg _) hC0

/-- Multiples. -/
theorem smul (c : ℂ) (hf : IsBddMeasurable f) : IsBddMeasurable (c • f) :=
  (const c).mul hf

/-- Differences. -/
theorem sub (hf : IsBddMeasurable f) (hg : IsBddMeasurable g) : IsBddMeasurable (f - g) := by
  have h : f - g = f + (-1 : ℂ) • g := by
    funext x
    simp [sub_eq_add_neg]
  rw [h]
  exact hf.add (hg.smul _)

/-- Complex conjugates. -/
theorem star (hf : IsBddMeasurable f) : IsBddMeasurable (fun x => starRingEnd ℂ (f x)) := by
  obtain ⟨C, hC⟩ := hf.bound
  exact ⟨Complex.continuous_conj.measurable.comp hf.measurable, C,
    fun x => (RCLike.norm_conj _).trans_le (hC x)⟩

/-- Indicator functions of measurable sets. -/
theorem indicator {s : Set α} (hs : MeasurableSet s) :
    IsBddMeasurable (s.indicator (1 : α → ℂ)) := by
  refine ⟨measurable_one.indicator hs, 1, fun x => ?_⟩
  refine (norm_indicator_le_norm_self _ _).trans ?_
  simp

/-- A bounded measurable function is integrable against a finite measure. -/
theorem integrable (hf : IsBddMeasurable f) (μ : Measure α) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := hf.bound
  exact Integrable.of_bound hf.measurable.aestronglyMeasurable C (Eventually.of_forall hC)

end IsBddMeasurable

/-- `∫ 1_s dμ = μ(s)`, for the complex indicator function. -/
theorem integral_indicator_one_complex (μ : Measure α) {s : Set α} (hs : MeasurableSet s) :
    ∫ x, s.indicator (1 : α → ℂ) x ∂μ = (μ.real s : ℂ) := by
  rw [integral_indicator hs]
  simp

variable {ι : Type*} [Fintype ι] (μ : ι → Measure α) [∀ j, IsFiniteMeasure (μ j)] (c : ι → ℂ)
  (h : ι → α → ℂ)

/-- A linear identity between integrals that holds for all indicator functions holds for all
bounded measurable functions. -/
theorem sum_integral_eq_zero_of_indicator (hh : ∀ j, IsBddMeasurable (h j))
    (H0 : ∀ s, MeasurableSet s → ∑ j, c j * ∫ x, s.indicator 1 x * h j x ∂μ j = 0)
    {f : α → ℂ} (hf : IsBddMeasurable f) : ∑ j, c j * ∫ x, f x * h j x ∂μ j = 0 := by
  have hint : ∀ (g : α → ℂ), IsBddMeasurable g → ∀ j, Integrable (fun x => g x * h j x) (μ j) :=
    fun g hg j => (hg.mul (hh j)).integrable _
  have hsimple : ∀ g : SimpleFunc α ℂ,
      IsBddMeasurable g ∧ ∑ j, c j * ∫ x, g x * h j x ∂μ j = 0 := by
    intro g
    induction g using SimpleFunc.induction with
    | const a hs =>
      rename_i s
      have e : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const α a) (SimpleFunc.const α 0))
          = a • s.indicator (1 : α → ℂ) := by
        funext x
        by_cases hx : x ∈ s <;> simp [hx]
      rw [e]
      refine ⟨(IsBddMeasurable.indicator hs).smul a, ?_⟩
      have : ∀ j, ∫ x, (a • s.indicator (1 : α → ℂ)) x * h j x ∂μ j
          = a * ∫ x, s.indicator 1 x * h j x ∂μ j := by
        intro j
        rw [← integral_const_mul]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
      simp only [this, mul_left_comm (c _) a, ← Finset.mul_sum, H0 s hs, mul_zero]
    | add hdisj hg hk =>
      rename_i g k
      refine ⟨by simpa using hg.1.add hk.1, ?_⟩
      have : ∀ j, ∫ x, (g + k : SimpleFunc α ℂ) x * h j x ∂μ j
          = (∫ x, g x * h j x ∂μ j) + ∫ x, k x * h j x ∂μ j := by
        intro j
        rw [← integral_add (hint _ hg.1 j) (hint _ hk.1 j)]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [FunLike.coe_add, Pi.add_apply, add_mul]
      simp only [this, mul_add, Finset.sum_add_distrib, hg.2, hk.2, add_zero]
  obtain ⟨C, hC0, hC⟩ := hf.exists_nonneg_bound
  have hsm : StronglyMeasurable f := hf.measurable.stronglyMeasurable
  set g := hsm.approxBounded C with hg
  have hlim : Tendsto (fun n => ∑ j, c j * ∫ x, g n x * h j x ∂μ j) atTop
      (𝓝 (∑ j, c j * ∫ x, f x * h j x ∂μ j)) := by
    refine tendsto_finsetSum _ fun j _ => Tendsto.const_mul _ ?_
    obtain ⟨D, hD0, hD⟩ := (hh j).exists_nonneg_bound
    refine tendsto_integral_of_dominated_convergence (fun _ => C * D)
      (fun n => (hint _ (hsimple (g n)).1 j).aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul]
      exact mul_le_mul (hsm.norm_approxBounded_le hC0 n x) (hD x) (norm_nonneg _) hC0
    · exact (hsm.tendsto_approxBounded_of_norm_le (hC x)).mul_const _
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr fun n => ((hsimple (g n)).2).symm)

/-- A linear identity between integrals that holds for all continuous functions with compact
support holds for all indicator functions of measurable sets. -/
theorem sum_integral_indicator_eq_zero_of_compactSupport [TopologicalSpace α] [BorelSpace α]
    [R1Space α] [WeaklyLocallyCompactSpace α] [∀ j, (μ j).Regular]
    (hh : ∀ j, IsBddMeasurable (h j))
    (H0 : ∀ g : α → ℂ, Continuous g → HasCompactSupport g →
      ∑ j, c j * ∫ x, g x * h j x ∂μ j = 0)
    {s : Set α} (hs : MeasurableSet s) : ∑ j, c j * ∫ x, s.indicator 1 x * h j x ∂μ j = 0 := by
  set ν : Measure α := ∑ j, μ j with hν
  have hle : ∀ j, μ j ≤ ν := fun j => by
    refine Measure.le_iff.mpr fun t _ => ?_
    rw [hν, sum_apply]
    exact Finset.single_le_sum (f := fun i => μ i t) (fun _ _ => zero_le) (Finset.mem_univ j)
  have hfin : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [hν, sum_apply]
    exact ENNReal.sum_lt_top.mpr fun j _ => measure_lt_top _ _
  have hreg : ν.Regular := by
    rw [hν]
    have : ∀ t : Finset ι, (∑ j ∈ t, μ j).Regular := by
      classical
      intro t
      induction t using Finset.induction with
      | empty => rw [Finset.sum_empty]; infer_instance
      | insert a t ha ih =>
        rw [Finset.sum_insert ha]
        infer_instance
    exact this _
  have hind := (IsBddMeasurable.indicator hs).integrable ν
  choose C hC0 hC using fun j => (hh j).exists_nonneg_bound
  rw [← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set K := ∑ j, ‖c j‖ * C j with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => mul_nonneg (norm_nonneg _) (hC0 j)
  obtain ⟨g, hgs, hg, hgc, hgi⟩ :=
    hind.exists_hasCompactSupport_integral_sub_le (ε := ε / (K + 1)) (by positivity)
  have hgj : ∀ j, Integrable g (μ j) := fun j => hgi.mono_measure (hle j)
  have hij : ∀ j, Integrable (s.indicator (1 : α → ℂ)) (μ j) := fun j =>
    (IsBddMeasurable.indicator hs).integrable _
  have hmul : ∀ (k : α → ℂ) (j), Integrable k (μ j) → Integrable (fun x => k x * h j x) (μ j) :=
    fun k j hk => hk.mul_bdd (hh j).measurable.aestronglyMeasurable
      (Eventually.of_forall (hC j))
  have key : ∑ j, c j * ∫ x, s.indicator 1 x * h j x ∂μ j
      = ∑ j, c j * ∫ x, (s.indicator 1 x - g x) * h j x ∂μ j := by
    have : ∑ j, c j * ∫ x, (s.indicator 1 x - g x) * h j x ∂μ j
        = (∑ j, c j * ∫ x, s.indicator 1 x * h j x ∂μ j) - ∑ j, c j * ∫ x, g x * h j x ∂μ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, ← integral_sub (hmul _ j (hij j)) (hmul _ j (hgj j))]
      simp only [sub_mul]
    rw [this, H0 g hgc hgs, sub_zero]
  have hb : ∀ j, ‖c j * ∫ x, (s.indicator 1 x - g x) * h j x ∂μ j‖
      ≤ ‖c j‖ * C j * (ε / (K + 1)) := by
    intro j
    rw [norm_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h1 : ‖∫ x, (s.indicator 1 x - g x) * h j x ∂μ j‖
        ≤ ∫ x, C j * ‖s.indicator 1 x - g x‖ ∂μ j := by
      refine norm_integral_le_of_norm_le (((hij j).sub (hgj j)).norm.const_mul _)
        (Eventually.of_forall fun x => ?_)
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC j x) (norm_nonneg _)
    refine h1.trans ?_
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hg) (hC0 j)
    exact integral_mono_measure (hle j) (Eventually.of_forall fun _ => norm_nonneg _)
      (hind.sub hgi).norm
  rw [key, zero_add]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans ?_)
  rw [← Finset.sum_mul, ← hK, mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

end PhysicsMath.Mathematics
