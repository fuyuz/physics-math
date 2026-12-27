module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integrals over boxes

Pure analysis; no physical assumption is used.

## Main results
- `eq_zero_of_setIntegral_Icc_eq_zero`: a continuous function whose integral over every box is zero
  vanishes
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology

namespace PhysicsMath.Mathematics

variable {d : ℕ} {g : (Fin d → ℝ) → ℝ}

/-- A continuous function has a positive integral over some box around a point where it is
positive. -/
theorem exists_setIntegral_Icc_pos (hg : Continuous g) {x : Fin d → ℝ} (hx : 0 < g x) :
    ∃ a b : Fin d → ℝ, a ≤ b ∧ 0 < ∫ y in Icc a b, g y := by
  obtain ⟨ε, hε, hpos⟩ :=
    Metric.eventually_nhds_iff.1 (continuousAt_const.eventually_lt hg.continuousAt hx)
  have hab : ∀ i, x i - ε / 2 < x i + ε / 2 := fun i => by linarith
  refine ⟨fun i => x i - ε / 2, fun i => x i + ε / 2, fun i => (hab i).le, ?_⟩
  have hbox : ∀ y ∈ Icc (fun i => x i - ε / 2) (fun i => x i + ε / 2), 0 < g y := by
    intro y hy
    refine hpos ((dist_pi_lt_iff hε).2 fun i => ?_)
    have h₁ : x i - ε / 2 ≤ y i := hy.1 i
    have h₂ : y i ≤ x i + ε / 2 := hy.2 i
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => (hbox y hy).le))
    hg.continuousOn.integrableOn_Icc,
    inter_eq_right.2 fun y hy => Function.mem_support.2 (hbox y hy).ne', Real.volume_Icc_pi,
    CanonicallyOrderedAdd.prod_pos]
  exact fun i _ => ENNReal.ofReal_pos.2 (sub_pos.2 (hab i))

/-- A continuous function whose integral over every box is zero vanishes. -/
theorem eq_zero_of_setIntegral_Icc_eq_zero (hg : Continuous g)
    (h : ∀ a b : Fin d → ℝ, a ≤ b → ∫ y in Icc a b, g y = 0) (x : Fin d → ℝ) : g x = 0 := by
  rcases lt_trichotomy (g x) 0 with hx | hx | hx
  · obtain ⟨a, b, hab, hpos⟩ := exists_setIntegral_Icc_pos (g := fun y => -g y) hg.neg
      (x := x) (neg_pos.2 hx)
    rw [integral_neg, h a b hab, neg_zero] at hpos
    exact absurd hpos (lt_irrefl 0)
  · exact hx
  · obtain ⟨a, b, hab, hpos⟩ := exists_setIntegral_Icc_pos hg hx
    exact absurd (h a b hab) hpos.ne'

end PhysicsMath.Mathematics
