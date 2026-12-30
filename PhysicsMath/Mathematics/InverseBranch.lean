module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A solution of `u' = F(u)` that approaches a zero of `F`

If `F` is positive and continuous below a zero `b`, with `F y ≤ C (b - y)`, then `u' = F(u)` has a
solution through any `y₀ < b` for all positive times. It increases towards `b` without reaching it.
It is the inverse of `y ↦ ∫ 1/F`. Pure analysis; no physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Real MeasureTheory Set Filter
open scoped Topology

/-- The integral of `1/F` grows beyond all bounds at a zero `b` of `F` that is approached at
most linearly. -/
private theorem exists_lt_integral_inv {F : ℝ → ℝ} {lo y₀ b C : ℝ} (hlo : lo < y₀) (hb : y₀ < b)
    (hC : 0 < C) (pos : ∀ y ∈ Ico lo b, 0 < F y) (le : ∀ y ∈ Ico lo b, F y ≤ C * (b - y))
    (integrable : ∀ p ∈ Ioo lo b, ∀ q ∈ Ioo lo b,
      IntervalIntegrable (fun y => (F y)⁻¹) volume p q) (x : ℝ) :
    ∃ y ∈ Ioo lo b, y₀ ≤ y ∧ x < ∫ t in y₀..y, (F t)⁻¹ := by
  have y0I : y₀ ∈ Ioo lo b := ⟨hlo, hb⟩
  set d := (b - y₀) * exp (-(C * (|x| + 1))) with hd
  have d0 : 0 < d := mul_pos (sub_pos.2 hb) (exp_pos _)
  have dle : d ≤ b - y₀ := mul_le_of_le_one_right (sub_pos.2 hb).le
    (exp_le_one_iff.2 (neg_nonpos.2 (by positivity)))
  have yI : b - d ∈ Ioo lo b := ⟨by linarith, by linarith⟩
  have y0y : y₀ ≤ b - d := by linarith
  refine ⟨b - d, yI, y0y, ?_⟩
  have below : ∀ t ∈ Icc y₀ (b - d), 0 < b - t := fun t ht => by linarith [ht.2]
  have primitive : ∫ t in y₀..(b - d), C⁻¹ * (b - t)⁻¹ = |x| + 1 := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t => t⁻¹), sub_sub_cancel,
      integral_inv_of_pos d0 (sub_pos.2 hb), hd, div_mul_cancel_left₀ (sub_pos.2 hb).ne',
      ← exp_neg, neg_neg, log_exp]
    field_simp
  have int : IntervalIntegrable (fun t => C⁻¹ * (b - t)⁻¹) volume y₀ (b - d) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le y0y]
    exact continuousOn_const.mul ((continuousOn_const.sub continuousOn_id).inv₀
      fun t ht => (below t ht).ne')
  have le' : ∫ t in y₀..(b - d), C⁻¹ * (b - t)⁻¹ ≤ ∫ t in y₀..(b - d), (F t)⁻¹ := by
    refine intervalIntegral.integral_mono_on y0y int (integrable _ y0I _ yI) fun t ht => ?_
    have htI : t ∈ Ico lo b := ⟨hlo.le.trans ht.1, by linarith [below t ht]⟩
    rw [← mul_inv]
    exact inv_anti₀ (pos t htI) (le t htI)
  linarith [le_abs_self x]

/-- **The increasing branch of `u' = F(u)`** from `y₀` towards the zero `b` of `F`, defined on a
neighbourhood `(-ε, ∞)` of the half line. -/
theorem exists_increasing_branch {F : ℝ → ℝ} {lo y₀ b C : ℝ} (hlo : lo < y₀) (hb : y₀ < b)
    (hC : 0 < C) (cont : ContinuousOn F (Ico lo b)) (pos : ∀ y ∈ Ico lo b, 0 < F y)
    (le : ∀ y ∈ Ico lo b, F y ≤ C * (b - y)) :
    ∃ u : ℝ → ℝ, ∃ ε > 0, u 0 = y₀
      ∧ (∀ x, -ε < x → HasDerivAt u (F (u x)) x ∧ u x ∈ Ioo lo b)
      ∧ StrictMonoOn u (Ioi (-ε)) ∧ Tendsto u atTop (𝓝 b) := by
  set I := Ioo lo b with hI
  have y0I : y₀ ∈ I := ⟨hlo, hb⟩
  have inv_cont : ContinuousOn (fun y => (F y)⁻¹) (Ico lo b) :=
    cont.inv₀ fun y hy => (pos y hy).ne'
  have integrable : ∀ p ∈ I, ∀ q ∈ I, IntervalIntegrable (fun y => (F y)⁻¹) volume p q := by
    intro p hp q hq
    refine (inv_cont.mono fun y hy => ?_).intervalIntegrable
    rcases mem_uIcc.1 hy with h | h
    · exact ⟨hp.1.le.trans h.1, h.2.trans_lt hq.2⟩
    · exact ⟨hq.1.le.trans h.1, h.2.trans_lt hp.2⟩
  set Φ := fun y => ∫ t in y₀..y, (F t)⁻¹ with hΦ
  have deriv : ∀ y ∈ I, HasDerivAt Φ (F y)⁻¹ y := by
    intro y hy
    have c : ContinuousOn (fun y => (F y)⁻¹) I := inv_cont.mono Ioo_subset_Ico_self
    exact intervalIntegral.integral_hasDerivAt_right (integrable _ y0I _ hy)
      (c.stronglyMeasurableAtFilter isOpen_Ioo y hy) (c.continuousAt (isOpen_Ioo.mem_nhds hy))
  have cΦ : ContinuousOn Φ I := fun y hy => (deriv y hy).continuousAt.continuousWithinAt
  have mono : StrictMonoOn Φ I := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) cΦ fun y hy => ?_
    rw [interior_Ioo] at hy
    rw [(deriv y hy).deriv]
    exact inv_pos.2 (pos y (Ioo_subset_Ico_self hy))
  have Φ0 : Φ y₀ = 0 := intervalIntegral.integral_same
  set y₁ := (lo + y₀) / 2 with hy₁
  have y1I : y₁ ∈ I := ⟨by linarith, by linarith⟩
  have y10 : y₁ < y₀ := by linarith
  have neg : Φ y₁ < 0 := Φ0 ▸ mono y1I y0I y10
  have large : ∀ x : ℝ, ∃ y ∈ I, y₀ ≤ y ∧ x < Φ y :=
    exists_lt_integral_inv hlo hb hC pos le integrable
  set u := Function.invFunOn Φ I with hu
  have inv : ∀ x, Φ y₁ < x → u x ∈ Ioo y₁ b ∧ Φ (u x) = x := by
    intro x hx
    obtain ⟨y, hy, hy0, hxy⟩ := large x
    have sub : Icc y₁ y ⊆ I := fun t ht => ⟨y1I.1.trans_le ht.1, ht.2.trans_lt hy.2⟩
    obtain ⟨z, hz, hzx⟩ := intermediate_value_Icc (y10.le.trans hy0) (cΦ.mono sub)
      ⟨hx.le, hxy.le⟩
    have ex : ∃ z ∈ I, Φ z = x := ⟨z, sub hz, hzx⟩
    have h1 : u x ∈ I := Function.invFunOn_mem ex
    have h2 : Φ (u x) = x := Function.invFunOn_eq ex
    exact ⟨⟨(mono.lt_iff_lt y1I h1).1 (h2.symm ▸ hx), h1.2⟩, h2⟩
  have memI : ∀ x, Φ y₁ < x → u x ∈ I := fun x hx =>
    ⟨y1I.1.trans (inv x hx).1.1, (inv x hx).1.2⟩
  have umono : StrictMonoOn u (Ioi (Φ y₁)) := by
    intro p hp q hq h
    refine (mono.lt_iff_lt (memI p hp) (memI q hq)).1 ?_
    rwa [(inv p hp).2, (inv q hq).2]
  have left : ∀ y ∈ Ioo y₁ b, Φ y₁ < Φ y ∧ u (Φ y) = y := by
    intro y hy
    have yI : y ∈ I := ⟨y1I.1.trans hy.1, hy.2⟩
    have h := mono y1I yI hy.1
    exact ⟨h, mono.injOn (memI _ h) yI (inv _ h).2⟩
  refine ⟨u, -Φ y₁, by linarith, ?_, fun x hx => ?_, by rwa [neg_neg], ?_⟩
  · have := (left y₀ ⟨y10, hb⟩).2
    rwa [Φ0] at this
  · rw [neg_neg] at hx
    have image : u '' Ioi (Φ y₁) ∈ 𝓝 (u x) := by
      refine mem_of_superset (isOpen_Ioo.mem_nhds (inv x hx).1) fun y hy => ?_
      exact ⟨Φ y, (left y hy).1, (left y hy).2⟩
    have c : ContinuousAt u x := umono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hx) image
    have d := HasDerivAt.of_local_left_inverse c (deriv _ (memI x hx))
      (inv_ne_zero (pos _ (Ioo_subset_Ico_self (memI x hx))).ne')
      (eventually_of_mem (Ioi_mem_nhds hx) fun z hz => (inv z hz).2)
    rw [inv_inv] at d
    exact ⟨d, memI x hx⟩
  · refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
    · set y := max (c + (b - c) / 2) y₀ with hy
      have yb : y < b := max_lt (by linarith) hb
      have cy : c < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
      have yy : y ∈ Ioo y₁ b := ⟨y10.trans_le (le_max_right _ _), yb⟩
      filter_upwards [eventually_gt_atTop (Φ y)] with x hx
      have h1 : Φ y₁ < x := (left y yy).1.trans hx
      have := umono (left y yy).1 h1 hx
      rw [(left y yy).2] at this
      exact cy.trans this
    · filter_upwards [eventually_gt_atTop (Φ y₁)] with x hx
      exact (memI x hx).2.trans hc

end PhysicsMath.Mathematics
