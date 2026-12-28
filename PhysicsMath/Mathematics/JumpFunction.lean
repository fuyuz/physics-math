module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The fundamental theorem of calculus for functions with finitely many jumps

A real function that has a right derivative `D` at every point and a left limit at every point,
and that jumps at finitely many points only, is the integral of `D` plus the sum of its jumps.
Pure mathematics; no physical assumption is used.

## Main results
- `sub_eq_integral_add_sum_jumps`
-/

@[expose] public section

open Set Filter MeasureTheory
open scoped Topology

namespace PhysicsMath.Mathematics

/-- **A function with finitely many jumps**: `F b - F a` is the integral of the right derivative
plus the sum of the jumps `F s - Fl s`, where `Fl s` is the left limit at `s`. -/
theorem sub_eq_integral_add_sum_jumps {F Fl D : ℝ → ℝ} {a b : ℝ} {S : Finset ℝ} (hab : a ≤ b)
    (hS : ∀ s ∈ S, s ∈ Ioc a b)
    (hD : ∀ t ∈ Ico a b, HasDerivWithinAt F (D t) (Ici t) t)
    (hl : ∀ t ∈ Ioc a b, Tendsto F (𝓝[<] t) (𝓝 (Fl t)))
    (hjump : ∀ t ∈ Ioc a b, t ∉ S → F t = Fl t)
    (hint : IntervalIntegrable D volume a b)
    (hcont : ContinuousWithinAt F (Ici b) b) :
    F b - F a = (∫ t in a..b, D t) + ∑ s ∈ S, (F s - Fl s) := by
  classical
  set J : ℝ → ℝ := fun t => ∑ s ∈ S, if s ≤ t then F s - Fl s else 0 with hJ
  set G : ℝ → ℝ := fun t => F t - J t with hG
  -- the sum of the jumps is constant after every point
  have hJr : ∀ t : ℝ, ∀ᶠ u in 𝓝[≥] t, J u = J t := by
    intro t
    have h : ∀ᶠ u in 𝓝[≥] t, ∀ s ∈ S, (s ≤ u ↔ s ≤ t) := by
      rw [eventually_all_finset]
      intro s _
      by_cases hs : s ≤ t
      · filter_upwards [self_mem_nhdsWithin] with u (hu : t ≤ u)
        exact iff_of_true (hs.trans hu) hs
      · have : ∀ᶠ u in 𝓝[≥] t, u < s :=
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (not_le.1 hs))
        filter_upwards [this] with u hu
        exact iff_of_false (not_le.2 hu) hs
    refine h.mono fun u hu => Finset.sum_congr rfl fun s hs => ?_
    simp only [hu s hs]
  -- and before every point, without the jump at that point
  have hJl : ∀ t : ℝ, ∀ᶠ u in 𝓝[<] t, J u = J t - if t ∈ S then F t - Fl t else 0 := by
    intro t
    have h : ∀ᶠ u in 𝓝[<] t, ∀ s ∈ S, (s ≤ u ↔ s < t) := by
      rw [eventually_all_finset]
      intro s _
      by_cases hs : s < t
      · filter_upwards [Ioo_mem_nhdsLT hs] with u hu
        exact iff_of_true hu.1.le hs
      · filter_upwards [self_mem_nhdsWithin] with u (hu : u < t)
        exact iff_of_false (not_le.2 (hu.trans_le (not_lt.1 hs))) hs
    refine h.mono fun u hu => ?_
    have e : (if t ∈ S then F t - Fl t else 0)
        = ∑ s ∈ S, if s = t then F s - Fl s else 0 := by
      rw [Finset.sum_ite_eq']
    rw [e, hJ]
    simp only
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s hs => ?_
    rcases lt_trichotomy s t with h | h | h
    · simp [(hu s hs).2 h, h.le, h.ne]
    · subst h
      simp [hu s hs]
    · simp [(hu s hs), h.not_gt, h.not_ge, h.ne']
  have hGr : ∀ t ∈ Ico a b, HasDerivWithinAt G (D t) (Ici t) t := by
    intro t ht
    refine ((hD t ht).sub_const (J t)).congr_of_eventuallyEq ?_ rfl
    exact (hJr t).mono fun u hu => by simp only [hG, hu]
  have hGc : ContinuousOn G (Icc a b) := by
    intro t ht
    have hr : ContinuousWithinAt G (Ici t) t := by
      have hF : ContinuousWithinAt F (Ici t) t := by
        rcases ht.2.lt_or_eq with h | h
        · exact (hD t ⟨ht.1, h⟩).continuousWithinAt
        · rw [h]
          exact hcont
      refine (hF.sub (continuousWithinAt_const (b := J t))).congr_of_eventuallyEq ?_ rfl
      exact (hJr t).mono fun u hu => by simp only [hG, Pi.sub_apply, hu]
    have hlt : a < t → ContinuousWithinAt G (Iio t) t := by
      intro hat
      have htm : t ∈ Ioc a b := ⟨hat, ht.2⟩
      have h : Tendsto G (𝓝[<] t) (𝓝 (Fl t - (J t - if t ∈ S then F t - Fl t else 0))) := by
        refine ((hl t htm).sub_const _).congr' ?_
        exact (hJl t).mono fun u hu => by simp only [hG, hu]
      have e : Fl t - (J t - if t ∈ S then F t - Fl t else 0) = G t := by
        simp only [hG]
        split
        · ring
        · rename_i h
          rw [hjump t htm h]
          ring
      rwa [e] at h
    rcases ht.1.lt_or_eq with h | h
    · exact (continuousAt_iff_continuous_left'_right'.2
        ⟨hlt h, hr.mono Ioi_subset_Ici_self⟩).continuousWithinAt
    · rw [← h]
      rw [← h] at hr
      exact hr.mono Icc_subset_Ici_self
  have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hab hGc
    (fun t ht => (hGr t (Ioo_subset_Ico_self ht)).mono Ioi_subset_Ici_self) hint
  have ha : J a = 0 :=
    Finset.sum_eq_zero fun s hs => ite_eq_right (not_le.2 (hS s hs).1)
  have hbJ : J b = ∑ s ∈ S, (F s - Fl s) :=
    Finset.sum_congr rfl fun s hs => ite_eq_left (hS s hs).2
  rw [h]
  simp only [hG, ha, hbJ]
  ring

end PhysicsMath.Mathematics
