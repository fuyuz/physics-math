module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Points of period two of a decreasing map

A continuous decreasing map of an interval into itself that is steeper than `-1` at its fixed
point has a pair of points that it exchanges. Pure analysis; no physical assumption is used.
-/

@[expose] public section

namespace PhysicsMath.Mathematics

open Set Filter
open scoped Topology

/-- If `f` is antitone and continuous, maps `d` below `d`, has the fixed point `m < d` and
`f'(m) < -1`, then `f` exchanges two points `a < m < b ≤ d`. -/
theorem exists_two_cycle_of_deriv_lt_neg_one {f : ℝ → ℝ} {m d s : ℝ} (cont : Continuous f)
    (anti : Antitone f) (fixed : f m = m) (md : m < d) (top : f (f d) ≤ d)
    (slope : HasDerivAt f s m) (steep : s < -1) :
    ∃ a b, a < m ∧ m < b ∧ b ≤ d ∧ f a = b ∧ f b = a := by
  set h := fun x => f (f x) - x with hh
  have dh : HasDerivAt h (s * s - 1) m := by
    have outer : HasDerivAt f s (f m) := by rwa [fixed]
    exact (outer.comp m slope).sub (hasDerivAt_id m)
  have pos : 0 < s * s - 1 := by nlinarith
  have hm : h m = 0 := by simp only [hh, fixed, sub_self]
  have near : ∀ᶠ x in 𝓝[>] m, 0 < h x := by
    have q := (hasDerivAt_iff_tendsto_slope.1 dh).mono_left (nhdsGT_le_nhdsNE m)
    filter_upwards [q.eventually (eventually_gt_nhds pos), self_mem_nhdsWithin] with x hx
      (hxm : m < x)
    rw [slope_def_field, hm, sub_zero] at hx
    exact (div_pos_iff_of_pos_right (sub_pos.2 hxm)).1 hx
  obtain ⟨c, hc, mc, cd⟩ := (near.and (Ioo_mem_nhdsGT md)).exists
  have hd : h d ≤ 0 := sub_nonpos.2 top
  obtain ⟨b, hb, zero⟩ := intermediate_value_Icc' cd.le
    (((cont.comp cont).sub continuous_id).continuousOn (s := Icc c d))
    (show (0 : ℝ) ∈ Icc (h d) (h c) from ⟨hd, hc.le⟩)
  have period : f (f b) = b := sub_eq_zero.1 zero
  have mb : m < b := mc.trans_le hb.1
  have le : f b ≤ m := (anti mb.le).trans_eq fixed
  have ne : f b ≠ m := fun e => by
    rw [e, fixed] at period
    exact mb.ne period
  exact ⟨f b, b, lt_of_le_of_ne le ne, mb, hb.2, period, rfl⟩

end PhysicsMath.Mathematics
