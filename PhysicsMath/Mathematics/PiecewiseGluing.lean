module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Gluing functions on intervals of equal length

Given functions `g k`, one for each interval `[k s, (k+1) s]`, that agree at the common end points,
the function `t ↦ g ⌊t/s⌋ t` agrees with `g k` on the whole closed interval, is continuous if all
`g k` are, and is differentiable if their derivatives also agree. Pure analysis; no physical
assumption is used.

## Main results
- `glue_eq_of_mem_Icc`, `continuous_glue`, `hasDerivAt_glue`
- `hasDerivAt_of_eventually_hasDerivAt_of_ne`: the derivative at a point from those next to it
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {E : Type*} {g g' : ℤ → ℝ → E} {s : ℝ}

/-- The function that is `g k` on the interval `[k s, (k+1) s)`. -/
noncomputable def glue (g : ℤ → ℝ → E) (s t : ℝ) : E := g ⌊t / s⌋ t

/-- The glued function is `g k` on the closed interval `[k s, (k+1) s]`. -/
theorem glue_eq_of_mem_Icc (hs : 0 < s) (h : ∀ k : ℤ, g k ((k + 1) * s) = g (k + 1) ((k + 1) * s))
    (k : ℤ) {t : ℝ} (ht : t ∈ Icc (k * s) ((k + 1) * s)) : glue g s t = g k t := by
  rcases ht.2.eq_or_lt with rfl | hlt
  · have hf : ⌊(k + 1) * s / s⌋ = k + 1 := by
      rw [mul_div_cancel_right₀ _ hs.ne', Int.floor_add_one, Int.floor_intCast]
    rw [glue, hf, h]
  · have hf : ⌊t / s⌋ = k := by
      rw [Int.floor_eq_iff, le_div_iff₀ hs, div_lt_iff₀ hs]
      exact ⟨ht.1, hlt⟩
    rw [glue, hf]

/-- The two closed intervals around a point: one to the left and one to the right. -/
private theorem exists_intervals (hs : 0 < s) (t : ℝ) :
    ∃ i j : ℤ, t ∈ Icc (i * s) ((i + 1) * s) ∧ t ∈ Icc (j * s) ((j + 1) * s)
      ∧ Icc (i * s) ((i + 1) * s) ∈ 𝓝[≤] t ∧ Icc (j * s) ((j + 1) * s) ∈ 𝓝[≥] t := by
  set j := ⌊t / s⌋ with hj
  have h1 : (j : ℝ) * s ≤ t := (le_div_iff₀ hs).1 (Int.floor_le _)
  have h2 : t < (j + 1) * s := (div_lt_iff₀ hs).1 (Int.lt_floor_add_one _)
  rcases h1.eq_or_lt with h | h
  · have e : ((j - 1 : ℤ) + 1 : ℝ) * s = t := by
      push_cast
      rw [sub_add_cancel, h]
    have hlt : ((j - 1 : ℤ) : ℝ) * s < t := by
      push_cast
      linarith
    exact ⟨j - 1, j, ⟨hlt.le, e.ge⟩, ⟨h1, h2.le⟩, by rw [e]; exact Icc_mem_nhdsLE hlt,
      Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩⟩
  · exact ⟨j, j, ⟨h1, h2.le⟩, ⟨h1, h2.le⟩,
      mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds h h2), Icc_mem_nhdsGE_of_mem ⟨h1, h2⟩⟩

/-- The glued function is continuous if every piece is. -/
theorem continuous_glue [TopologicalSpace E] (hs : 0 < s)
    (h : ∀ k : ℤ, g k ((k + 1) * s) = g (k + 1) ((k + 1) * s)) (hg : ∀ k, Continuous (g k)) :
    Continuous (glue g s) := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  obtain ⟨i, j, hi, hj, hni, hnj⟩ := exists_intervals hs t
  refine continuousAt_iff_continuous_left_right.2 ⟨?_, ?_⟩
  · refine (hg i).continuousWithinAt.congr_of_eventuallyEq ?_ (glue_eq_of_mem_Icc hs h i hi)
    filter_upwards [hni] with u hu using glue_eq_of_mem_Icc hs h i hu
  · refine (hg j).continuousWithinAt.congr_of_eventuallyEq ?_ (glue_eq_of_mem_Icc hs h j hj)
    filter_upwards [hnj] with u hu using glue_eq_of_mem_Icc hs h j hu

/-- The glued function is differentiable if every piece is and the derivatives agree at the
common end points. -/
theorem hasDerivAt_glue [NormedAddCommGroup E] [NormedSpace ℝ E] (hs : 0 < s)
    (h : ∀ k : ℤ, g k ((k + 1) * s) = g (k + 1) ((k + 1) * s))
    (h' : ∀ k : ℤ, g' k ((k + 1) * s) = g' (k + 1) ((k + 1) * s))
    (hg : ∀ k t, HasDerivAt (g k) (g' k t) t) (t : ℝ) :
    HasDerivAt (glue g s) (glue g' s t) t := by
  obtain ⟨i, j, hi, hj, hni, hnj⟩ := exists_intervals hs t
  have h1 : HasDerivWithinAt (glue g s) (glue g' s t) (Iic t) t := by
    rw [glue_eq_of_mem_Icc hs h' i hi]
    refine (hg i t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_eq_of_mem_Icc hs h i hi)
    filter_upwards [hni] with u hu using glue_eq_of_mem_Icc hs h i hu
  have h2 : HasDerivWithinAt (glue g s) (glue g' s t) (Ici t) t := by
    rw [glue_eq_of_mem_Icc hs h' j hj]
    refine (hg j t).hasDerivWithinAt.congr_of_eventuallyEq ?_ (glue_eq_of_mem_Icc hs h j hj)
    filter_upwards [hnj] with u hu using glue_eq_of_mem_Icc hs h j hu
  have h3 := h1.union h2
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at h3

/-- If `f' = g` near `x` except at `x`, and `f` and `g` are continuous at `x`, then `f' x = g x`.
This is `hasDerivAt_of_hasDerivAt_of_ne` of Mathlib with a hypothesis near `x` only. -/
theorem hasDerivAt_of_eventually_hasDerivAt_of_ne [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {x : ℝ} (h : ∀ᶠ y in 𝓝[≠] x, HasDerivAt f (g y) y) (hf : ContinuousAt f x)
    (hg : ContinuousAt g x) : HasDerivAt f (g x) x := by
  have side : ∀ S ∈ 𝓝[≠] x, ∀ T ⊆ S, (∀ y ∈ S, HasDerivAt f (g y) y) →
      DifferentiableOn ℝ f T ∧ ∀ y ∈ T, g y = deriv f y := fun _ _ T hT d =>
    ⟨fun y hy => (d y (hT hy)).differentiableAt.differentiableWithinAt,
      fun y hy => (d y (hT hy)).deriv.symm⟩
  have hr : HasDerivWithinAt f (g x) (Ici x) x := by
    obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
      (nhdsWithin_mono x (fun _ hy => ne_of_gt hy) h)
    obtain ⟨d, e⟩ := side _ h (Ioo x b) hsub fun _ hy => hy
    refine hasDerivWithinAt_Ici_of_tendsto_deriv d hf.continuousWithinAt
      (Ioo_mem_nhdsGT hb) ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hb] with y hy using e y hy
  have hl : HasDerivWithinAt f (g x) (Iic x) x := by
    obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1
      (nhdsWithin_mono x (fun _ hy => ne_of_lt hy) h)
    obtain ⟨d, e⟩ := side _ h (Ioo a x) hsub fun _ hy => hy
    refine hasDerivWithinAt_Iic_of_tendsto_deriv d hf.continuousWithinAt
      (Ioo_mem_nhdsLT ha) ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [Ioo_mem_nhdsLT ha] with y hy using e y hy
  have := hl.union hr
  rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this

end PhysicsMath.Mathematics
