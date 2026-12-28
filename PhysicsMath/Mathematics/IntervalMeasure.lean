module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Measures on the half line

A measure on `ℝ` that lives on the positive times and gives every initial interval `(0, t]` the
mass `c t` is `c` times Lebesgue measure on the positive times. Pure measure theory; no physical
assumption is used.

## Main results
- `eq_smul_volume_restrict_Ioi`
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace PhysicsMath.Mathematics

/-- A measure that lives on `(0, ∞)` and gives `(0, t]` the mass `c t` is `c` times Lebesgue
measure there. -/
theorem eq_smul_volume_restrict_Ioi {ν : Measure ℝ} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (hpos : ∀ A, MeasurableSet A → ν A = ν (A ∩ Ioi 0))
    (hcount : ∀ t : ℝ, 0 ≤ t → ν (Ioc 0 t) = ENNReal.ofReal t * c) :
    ν = c • volume.restrict (Ioi 0) := by
  have hIoc : ∀ a b : ℝ, a < b → ν (Ioc a b) = (c • volume.restrict (Ioi 0)) (Ioc a b) := by
    intro a b _
    have e : Ioc a b ∩ Ioi 0 = Ioc (max a 0) b := by
      ext s
      simp only [mem_inter_iff, mem_Ioc, mem_Ioi, max_lt_iff]
      tauto
    rw [hpos _ measurableSet_Ioc, smul_apply, smul_eq_mul,
      Measure.restrict_apply measurableSet_Ioc, e, Real.volume_Ioc]
    set d := max a 0 with hd
    have hd0 : 0 ≤ d := le_max_right _ _
    rcases le_or_gt b d with h | h
    · rw [Ioc_eq_empty h.not_gt, measure_empty, ENNReal.ofReal_of_nonpos (sub_nonpos.2 h),
        mul_zero]
    have hsplit : ν (Ioc 0 d) + ν (Ioc d b) = ν (Ioc 0 b) := by
      rw [← measure_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc,
        Ioc_union_Ioc_eq_Ioc hd0 h.le]
    rw [hcount d hd0, hcount b (hd0.trans h.le)] at hsplit
    have e2 : ENNReal.ofReal b = ENNReal.ofReal d + ENNReal.ofReal (b - d) := by
      rw [← ENNReal.ofReal_add hd0 (sub_nonneg.2 h.le), add_sub_cancel]
    rw [e2, add_mul] at hsplit
    rw [(ENNReal.add_right_inj (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hc)).1 hsplit, mul_comm]
  have : IsLocallyFiniteMeasure ν := by
    refine ⟨fun s => ⟨Ioc (s - 1) (s + 1), Ioc_mem_nhds (by linarith) (by linarith), ?_⟩⟩
    rw [hIoc _ _ (by linarith), smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top
      ((Measure.restrict_le_self _).trans_lt measure_Ioc_lt_top)
  exact Measure.ext_of_Ioc ν _ hIoc

end PhysicsMath.Mathematics
