module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.Linarith

/-!
# Common tangents

If a continuous function on `[0, 1]` has at an inner point `c` no supporting line, and near both
ends it falls below every line through the end point, then a line supports it at two points, one on
each side of `c`. Pure analysis; no physical assumption is used.

## Main results
- `exists_common_tangent`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- **A common tangent** around a point without a supporting line. -/
theorem exists_common_tangent {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) {c : ℝ}
    (hc : c ∈ Ioo (0 : ℝ) 1) (h0 : ∀ s, ∃ x ∈ Ioc 0 c, f x - s * x < f 0)
    (h1 : ∀ s, ∃ x ∈ Ico c 1, f x - s * x < f 1 - s)
    (hc' : ∀ s, ¬IsMinOn (fun x => f x - s * x) (Icc 0 1) c) :
    ∃ s a b, a ∈ Ioo 0 c ∧ b ∈ Ioo c 1 ∧ (∀ x ∈ Icc (0 : ℝ) 1, f a + s * (x - a) ≤ f x)
      ∧ f b = f a + s * (b - a) := by
  set F : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict f) with hFdef
  have hF : Continuous F := hf.domRestrict.Icc_extend'
  have hFf : ∀ x ∈ Icc (0 : ℝ) 1, F x = f x := fun x hx => by
    rw [hFdef, IccExtend_of_mem _ _ hx, domRestrict_apply]
  have hL : Icc 0 c ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_right hc.2.le
  have hR : Icc c 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left hc.1.le
  have hmin : ∀ (s : ℝ) (K : Set ℝ), IsCompact K → K.Nonempty → ∃ x ∈ K,
      sInf ((fun x => F x - s * x) '' K) = F x - s * x ∧ ∀ y ∈ K, F x - s * x ≤ F y - s * y := by
    intro s K hK hne
    obtain ⟨x, hx, h⟩ := hK.exists_sInf_image_eq_and_le hne
      (f := fun x => F x - s * x) (by fun_prop)
    exact ⟨x, hx, h⟩
  set H : ℝ → ℝ := fun s => sInf ((fun x => F x - s * x) '' Icc 0 c)
    - sInf ((fun x => F x - s * x) '' Icc c 1) with hH
  have hHc : Continuous H := by
    have h2 : Continuous ↿(fun s x : ℝ => F x - s * x) := by
      unfold Function.HasUncurry.uncurry Function.hasUncurryInduction Function.hasUncurryBase
      fun_prop
    exact (isCompact_Icc.continuous_sInf h2).sub (isCompact_Icc.continuous_sInf h2)
  obtain ⟨m, hm, hmle⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one)
    hF.continuousOn
  set s₀ := -((F 0 - F m) / c) with hs₀
  set s₁ := (F 1 - F m) / (1 - c) with hs₁
  have hH0 : H s₀ ≤ 0 := by
    obtain ⟨x, hx, hxv, hxle⟩ := hmin s₀ _ isCompact_Icc (nonempty_Icc.2 hc.1.le)
    obtain ⟨y, hy, hyv, -⟩ := hmin s₀ _ isCompact_Icc (nonempty_Icc.2 hc.2.le)
    have h2 := hxle 0 ⟨le_rfl, hc.1.le⟩
    have h3 : F m ≤ F y := hmle (hR hy)
    have h4 : s₀ * c = -(F 0 - F m) := by
      rw [hs₀, neg_mul, div_mul_cancel₀ _ hc.1.ne']
    have h5 : s₀ ≤ 0 := neg_nonpos.2 (div_nonneg (sub_nonneg.2 (hmle ⟨le_rfl, zero_le_one⟩))
      hc.1.le)
    have h6 := mul_le_mul_of_nonpos_left hy.1 h5
    simp only [hH, hxv, hyv]
    linarith
  have hH1 : 0 ≤ H s₁ := by
    obtain ⟨x, hx, hxv, -⟩ := hmin s₁ _ isCompact_Icc (nonempty_Icc.2 hc.1.le)
    obtain ⟨y, hy, hyv, hyle⟩ := hmin s₁ _ isCompact_Icc (nonempty_Icc.2 hc.2.le)
    have h2 := hyle 1 ⟨hc.2.le, le_rfl⟩
    have h3 : F m ≤ F x := hmle (hL hx)
    have h4 : s₁ * (1 - c) = F 1 - F m := by
      rw [hs₁, div_mul_cancel₀ _ (sub_pos.2 hc.2).ne']
    have h5 : 0 ≤ s₁ := div_nonneg (sub_nonneg.2 (hmle ⟨zero_le_one, le_rfl⟩))
      (sub_pos.2 hc.2).le
    have h6 := mul_le_mul_of_nonneg_left hx.2 h5
    simp only [hH, hxv, hyv]
    linarith
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hHc.continuousOn (mem_uIcc_of_le hH0 hH1)
  obtain ⟨a, ha, hav, hale⟩ := hmin s _ isCompact_Icc (nonempty_Icc.2 hc.1.le)
  obtain ⟨b, hb, hbv, hble⟩ := hmin s _ isCompact_Icc (nonempty_Icc.2 hc.2.le)
  have hab : F a - s * a = F b - s * b := by
    rw [← hav, ← hbv]
    exact sub_eq_zero.1 hs
  have hglob : ∀ x ∈ Icc (0 : ℝ) 1, f a - s * a ≤ f x - s * x := by
    intro x hx
    rw [← hFf a (hL ha), ← hFf x hx]
    rcases le_total x c with h | h
    · exact hale x ⟨hx.1, h⟩
    · exact hab.le.trans (hble x ⟨h, hx.2⟩)
  have hfab : f a - s * a = f b - s * b := by
    rwa [← hFf a (hL ha), ← hFf b (hR hb)]
  have hac : a ≠ c := fun h => hc' s fun x hx => by
    rw [← h]
    exact hglob x hx
  have hbc : b ≠ c := fun h => hc' s fun x hx => by
    rw [← h]
    exact hfab.symm.le.trans (hglob x hx)
  have ha0 : a ≠ 0 := by
    intro h
    obtain ⟨x, hx, hlt⟩ := h0 s
    have h2 := hglob x (hL ⟨hx.1.le, hx.2⟩)
    rw [h, mul_zero, sub_zero] at h2
    exact h2.not_gt hlt
  have hb1 : b ≠ 1 := by
    intro h
    obtain ⟨x, hx, hlt⟩ := h1 s
    have h2 := hfab.symm.le.trans (hglob x (hR ⟨hx.1, hx.2.le⟩))
    rw [h, mul_one] at h2
    exact h2.not_gt hlt
  refine ⟨s, a, b, ⟨ha.1.lt_of_ne' ha0, ha.2.lt_of_ne hac⟩,
    ⟨hb.1.lt_of_ne' hbc, hb.2.lt_of_ne hb1⟩, fun x hx => ?_, ?_⟩
  · linarith [hglob x hx]
  · linarith

end PhysicsMath.Mathematics
