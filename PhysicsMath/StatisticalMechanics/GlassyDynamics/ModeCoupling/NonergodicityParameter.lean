module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhysicsMath.StatisticalMechanics.GlassyDynamics.ModeCoupling.Solution

/-!
# What the correlation of the mode-coupling equation does not forget

The correlation `φ(t)` of `Solution.lean` tends for `t → ∞` to the **largest** solution `f` in
`[0, 1]` of

  `f = (1 - f) F(f)`.

`f` is the nonergodicity parameter: `f = 0` is a liquid, which forgets its initial state, `f > 0`
is a glass, which keeps a part of it for ever. That `f` is a stationary value of the equation does
not yet say that the solution goes there; this is what is proved here.

## Physical assumptions (inputs that describe the system)
The mode-coupling equation (`Solution.lean`).

## Main definitions
- `IsNonergodicityParameter F f`: the largest solution of `f = (1 - f) F(f)` in `[0, 1]`

## Main results
- `IsModeCouplingSolution.tendsto_nonergodicityParameter`
- `exists_isNonergodicityParameter`

## References
- E. Leutheusser, Phys. Rev. A **29**, 2765 (1984)
- W. Götze, L. Sjögren, *General Properties of Certain Non-linear Integro-Differential Equations*,
  J. Math. Anal. Appl. **195**, 230 (1995)
-/

@[expose] public section

open MeasureTheory Set Filter intervalIntegral
open scoped Topology

namespace PhysicsMath.StatisticalMechanics.GlassyDynamics

variable {F φ φ' : ℝ → ℝ} {f g t : ℝ}

/-- **The nonergodicity parameter** of the kernel `F`: the largest solution of
`f = (1 - f) F(f)` in `[0, 1]`. -/
def IsNonergodicityParameter (F : ℝ → ℝ) (f : ℝ) : Prop :=
  IsGreatest {x | x ∈ Icc (0 : ℝ) 1 ∧ x = (1 - x) * F x} f

theorem IsNonergodicityParameter.unique (h : IsNonergodicityParameter F f)
    (h' : IsNonergodicityParameter F g) : f = g :=
  IsGreatest.unique h h'

namespace IsModeCouplingSolution

/-- **The correlation stays above every solution of `g = (1 - g) F(g)`.** -/
theorem gt_of_fixedPoint (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F)
    (hg : g ∈ Icc (0 : ℝ) 1) (hfix : g = (1 - g) * F g) (ht : 0 ≤ t) : g < φ t := by
  have hg1 : g < 1 := hg.2.lt_of_ne fun h1 => by
    rw [h1, sub_self, zero_mul] at hfix
    exact one_ne_zero hfix
  by_contra hle
  -- the first time at which `φ` is down at `g`
  set S : Set ℝ := Icc 0 t ∩ φ ⁻¹' Iic g with hS
  have hSc : IsClosed S := (h.continuousOn_fun.mono
    Icc_subset_Ici_self).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_Iic
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1.1⟩
  have hT := hSc.csInf_mem ⟨t, ⟨ht, le_rfl⟩, not_lt.1 hle⟩ hbdd
  set T := sInf S with hTdef
  have hT0 : 0 ≤ T := hT.1.1
  have habove : ∀ s ∈ Icc 0 T, g ≤ φ s := by
    have hT' : 0 < T := hT0.lt_of_ne fun h0 => by
      have h2 : φ T ≤ g := hT.2
      rw [← h0, h.initial] at h2
      exact not_le.2 hg1 h2
    have hlt : ∀ s ∈ Ico 0 T, g ≤ φ s := fun s hs => by
      by_contra hc
      exact not_le.2 hs.2 (csInf_le hbdd ⟨⟨hs.1, hs.2.le.trans hT.1.2⟩, (not_le.1 hc).le⟩)
    have hcl : Icc 0 T = closure (Ico 0 T) := (closure_Ico hT'.ne).symm
    exact fun s hs => le_on_closure hlt continuousOn_const
      (h.continuousOn_fun.mono (hcl ▸ Icc_subset_Ici_self)) (hcl ▸ hs)
  -- there the derivative would not be negative
  have hφT : φ T = g := le_antisymm hT.2 (habove T ⟨hT0, le_rfl⟩)
  have hφ'i : IntervalIntegrable φ' volume 0 T :=
    (h.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hT0
  have hint : ∫ s in 0..T, φ' s = g - 1 := by
    rw [← hφT, ← h.initial]
    refine integral_eq_sub_of_hasDeriv_right_of_le hT0
      (h.continuousOn_fun.mono Icc_subset_Ici_self) (fun s hs => ?_) hφ'i
    exact ((h.hasDerivWithinAt s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hle' : ∫ s in 0..T, F (φ (T - s)) * φ' s ≤ ∫ s in 0..T, F g * φ' s := by
    refine integral_mono_on hT0 (h.intervalIntegrable_memory hF.contDiff.continuous hT0)
      (hφ'i.const_mul _) fun s hs => ?_
    have h1 : T - s ∈ Icc 0 T := ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩
    exact mul_le_mul_of_nonpos_right (hF.monotoneOn hg (h.mem_Icc hF h1.1) (habove _ h1))
      (h.deriv_neg hF hs.1).le
  rw [intervalIntegral.integral_const_mul, hint] at hle'
  have heq := h.equation T hT0
  have hneg := h.deriv_neg hF hT0
  rw [hφT] at heq
  have : F g * (g - 1) = -g := by linear_combination hfix
  linarith

/-- The memory term tends to `F(f) (f - 1)`, if `φ` tends to `f`. -/
private theorem tendsto_memory (h : IsModeCouplingSolution F φ φ') (hF : IsMemoryKernel F)
    (hf : Tendsto φ atTop (𝓝 f)) :
    Tendsto (fun t => ∫ s in 0..t, F (φ (t - s)) * φ' s) atTop (𝓝 (F f * (f - 1))) := by
  have hFc := hF.contDiff.continuous
  have hφ'i : ∀ t, 0 ≤ t → IntervalIntegrable φ' volume 0 t := fun t ht =>
    (h.continuousOn.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc ht
  have hint : ∀ t, 0 ≤ t → ∫ s in 0..t, φ' s = φ t - 1 := fun t ht => by
    rw [← h.initial]
    refine integral_eq_sub_of_hasDeriv_right_of_le ht
      (h.continuousOn_fun.mono Icc_subset_Ici_self) (fun s hs => ?_) (hφ'i t ht)
    exact ((h.hasDerivWithinAt s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
  have hIoi : IntegrableOn φ' (Ioi 0) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded 1 0 (l := atTop) (b := id)
      (fun t => ?_) tendsto_id ?_
    · exact ((h.continuousOn.mono Icc_subset_Ici_self).integrableOn_compact
        isCompact_Icc).mono_set Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have e : ∫ s in 0..t, ‖φ' s‖ = ∫ s in 0..t, -φ' s := by
        refine integral_congr fun s hs => ?_
        rw [uIcc_of_le ht] at hs
        exact Real.norm_of_nonpos (h.deriv_neg hF hs.1).le
      rw [id, e, intervalIntegral.integral_neg, hint t ht]
      linarith [h.pos hF ht]
  have htot : ∫ s in Ioi 0, φ' s = f - 1 := by
    refine tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 0 hIoi tendsto_id) ?_
    refine (hf.sub_const 1).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hint t ht).symm
  have hlim : Tendsto (fun t => ∫ s in Ioi 0, (Iic t).indicator (fun s => F (φ (t - s)) * φ' s) s)
      atTop (𝓝 (∫ s in Ioi 0, F f * φ' s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => F 1 * ‖φ' s‖) ?_ ?_
      (hIoi.norm.const_mul _) ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [aestronglyMeasurable_indicator_iff measurableSet_Iic,
        Measure.restrict_restrict
    measurableSet_Iic, inter_comm, Ioi_inter_Iic]
      exact ((h.intervalIntegrable_memory hFc ht).1).aestronglyMeasurable
    · filter_upwards with t
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun s hs => ?_)
      have hF1 : 0 ≤ F 1 := hF.nonneg (right_mem_Icc.2 zero_le_one)
      by_cases hst : s ∈ Iic t
      · have hmem := h.mem_Icc hF (sub_nonneg.2 (mem_Iic.1 hst))
        rw [indicator_of_mem hst, norm_mul, Real.norm_of_nonneg (hF.nonneg hmem)]
        exact mul_le_mul_of_nonneg_right
          (hF.monotoneOn hmem (right_mem_Icc.2 zero_le_one) hmem.2) (norm_nonneg _)
      · rw [indicator_of_notMem hst, norm_zero]
        exact mul_nonneg hF1 (norm_nonneg _)
    · refine Eventually.of_forall fun s => ?_
      have h1 : Tendsto (fun t => F (φ (t - s)) * φ' s) atTop (𝓝 (F f * φ' s)) :=
        ((hFc.tendsto f).comp (hf.comp (tendsto_atTop_add_const_right atTop (-s)
          tendsto_id))).mul_const _
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop s] with t ht
      rw [indicator_of_mem (mem_Iic.2 ht)]
  rw [MeasureTheory.integral_const_mul, htot] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [MeasureTheory.integral_indicator measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic, inter_comm, Ioi_inter_Iic,
    intervalIntegral.integral_of_le ht]

/-- **The correlation tends to the nonergodicity parameter**, the largest solution of
`f = (1 - f) F(f)`. -/
theorem tendsto_nonergodicityParameter (h : IsModeCouplingSolution F φ φ')
    (hF : IsMemoryKernel F) (hf : IsNonergodicityParameter F f) : Tendsto φ atTop (𝓝 f) := by
  -- a decreasing function that is bounded below has a limit
  have hanti : Antitone fun t => φ (max t 0) := fun a b hab =>
    (h.strictAntiOn hF).antitoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
  have hbdd : BddBelow (range fun t => φ (max t 0)) :=
    ⟨0, forall_mem_range.2 fun t => (h.pos hF (le_max_right t 0)).le⟩
  set L := ⨅ t, φ (max t 0) with hL
  have hlim : Tendsto φ atTop (𝓝 L) := by
    refine (tendsto_atTop_ciInf hanti hbdd).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [max_eq_left ht]
  have hLmem : L ∈ Icc (0 : ℝ) 1 :=
    ⟨le_ciInf fun t => (h.pos hF (le_max_right t 0)).le,
      (ciInf_le hbdd 0).trans (h.le_one hF (le_max_right _ _))⟩
  -- the derivative has the limit `-L + (1 - L) F(L)`, which must vanish
  have hd : Tendsto φ' atTop (𝓝 (-L - F L * (L - 1))) := by
    refine ((hlim.neg).sub (h.tendsto_memory hF hlim)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linear_combination -(h.equation t ht)
  have hslope : ∀ t : ℝ, 0 < t → ∃ c ∈ Ioo t (t + 1), φ' c = φ (t + 1) - φ t := fun t ht => by
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope φ φ' (lt_add_one t)
      (h.continuousOn_fun.mono fun x hx => ht.le.trans hx.1) fun x hx =>
      (h.hasDerivWithinAt x (ht.trans hx.1).le).hasDerivAt (Ici_mem_nhds (ht.trans hx.1))
    exact ⟨c, hc, by rw [hc', add_sub_cancel_left, div_one]⟩
  choose! c hc hc' using hslope
  have hzero : Tendsto (fun t => φ (t + 1) - φ t) atTop (𝓝 0) := by
    rw [← sub_self L]
    exact (hlim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hlim
  have hctop : Tendsto c atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht using (hc t ht).1.le) tendsto_id
  have h0 : -L - F L * (L - 1) = 0 := by
    refine tendsto_nhds_unique (hd.comp hctop) (hzero.congr' ?_)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (hc' t ht).symm
  have hfix : L = (1 - L) * F L := by linear_combination -1 * h0
  have hLf : L ≤ f := hf.2 ⟨hLmem, hfix⟩
  have hfL : f ≤ L := ge_of_tendsto hlim (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (h.gt_of_fixedPoint hF hf.1.1 hf.1.2 ht).le)
  rwa [le_antisymm hLf hfL] at hlim

end IsModeCouplingSolution

/-- Every memory kernel has a nonergodicity parameter. -/
theorem exists_isNonergodicityParameter (hF : IsMemoryKernel F) :
    ∃ f, IsNonergodicityParameter F f := by
  have hFc := hF.contDiff.continuous
  have hc : IsCompact {x | x ∈ Icc (0 : ℝ) 1 ∧ x = (1 - x) * F x} :=
    isCompact_Icc.inter_right (isClosed_eq continuous_id (by fun_prop))
  refine hc.exists_isGreatest ?_
  have h0 : (0 : ℝ) ≤ (1 - 0) * F 0 - 0 := by simpa using hF.nonneg_zero
  have h1 : (1 - 1) * F 1 - 1 ≤ (0 : ℝ) := by simp
  obtain ⟨x, hx, h⟩ := intermediate_value_Icc' (f := fun x => (1 - x) * F x - x) zero_le_one
    (Continuous.continuousOn (by fun_prop)) ⟨h1, h0⟩
  exact ⟨x, hx, (sub_eq_zero.1 h).symm⟩

end PhysicsMath.StatisticalMechanics.GlassyDynamics
