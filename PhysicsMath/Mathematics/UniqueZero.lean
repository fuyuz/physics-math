module

public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# A function that grows with a positive slope has exactly one zero

Pure analysis; no physical assumption is used.

## Main results
- `existsUnique_eq_zero_of_le_slope`
-/

@[expose] public section

open Set

namespace PhysicsMath.Mathematics

/-- A continuous function that grows at least with a positive slope has exactly one zero. -/
theorem existsUnique_eq_zero_of_le_slope {f : ℝ → ℝ} {m : ℝ} (hm : 0 < m) (hf : Continuous f)
    (h : ∀ a b, a ≤ b → m * (b - a) ≤ f b - f a) : ∃! x, f x = 0 := by
  have hmono : StrictMono f := fun a b hab => by
    have := h a b hab.le
    nlinarith [mul_pos hm (sub_pos.2 hab)]
  set R := |f 0| / m with hR
  have hR0 : 0 ≤ R := by positivity
  have hmR : m * R = |f 0| := by
    rw [hR]
    field_simp
  have h1 : 0 ≤ f R := by
    have := h 0 R hR0
    rw [sub_zero, hmR] at this
    linarith [neg_abs_le (f 0)]
  have h2 : f (-R) ≤ 0 := by
    have := h (-R) 0 (neg_nonpos.2 hR0)
    rw [zero_sub, neg_neg, hmR] at this
    linarith [le_abs_self (f 0)]
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hf.continuousOn ⟨h2, h1⟩
  exact ⟨x, hx, fun y hy => hmono.injective (hy.trans hx.symm)⟩

end PhysicsMath.Mathematics
