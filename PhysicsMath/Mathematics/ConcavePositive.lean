module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A concave function on the whole line that stays positive is constant

Pure analysis; no physical assumption is used.

## Main results
- `deriv_eq_zero_of_antitone_deriv_of_pos`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- A differentiable function on `ℝ` with decreasing derivative and positive values has the
derivative zero: otherwise its tangent goes below zero, and the function lies below it. -/
theorem deriv_eq_zero_of_antitone_deriv_of_pos {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (ha : Antitone (deriv f)) (hpos : ∀ x, 0 < f x) (x : ℝ) : deriv f x = 0 := by
  by_contra hm
  have htan : ∀ y, f y ≤ f x + deriv f x * (y - x) := by
    intro y
    rcases lt_trichotomy x y with h | rfl | h
    · obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
        hf.differentiableOn
      have hle := ha hc.1.le
      rw [e, div_le_iff₀ (sub_pos.2 h)] at hle
      linarith
    · simp
    · obtain ⟨c, hc, e⟩ := exists_deriv_eq_slope f h hf.continuous.continuousOn
        hf.differentiableOn
      have hle := ha hc.2.le
      rw [e, le_div_iff₀ (sub_pos.2 h)] at hle
      linarith
  have h := htan (x - f x / deriv f x)
  have e : deriv f x * (x - f x / deriv f x - x) = -f x := by
    field_simp
    ring
  rw [e, add_neg_cancel] at h
  exact (hpos _).not_ge h

end PhysicsMath.Mathematics
