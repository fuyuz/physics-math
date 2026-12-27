module

public import PhysicsMath.Mathematics.BoxIntegral

/-!
# Signs of integrals over boxes

Pure analysis; no physical assumption is used.

## Main results
- `nonneg_of_setIntegral_Icc_nonneg`: a continuous function whose integral over every box is
  nonnegative is nonnegative
- `setIntegral_Icc_pos`: a function that is positive and continuous on a box with nonempty interior
  has a positive integral over it
-/

@[expose] public section

open MeasureTheory Set

namespace PhysicsMath.Mathematics

variable {d : ℕ} {g : (Fin d → ℝ) → ℝ}

/-- A continuous function whose integral over every box is nonnegative is nonnegative. -/
theorem nonneg_of_setIntegral_Icc_nonneg (hg : Continuous g)
    (h : ∀ a b : Fin d → ℝ, a ≤ b → 0 ≤ ∫ y in Icc a b, g y) (x : Fin d → ℝ) : 0 ≤ g x := by
  by_contra hx
  obtain ⟨a, b, hab, hpos⟩ := exists_setIntegral_Icc_pos (g := fun y => -g y) hg.neg
    (x := x) (neg_pos.2 (not_le.1 hx))
  rw [integral_neg] at hpos
  linarith [h a b hab]

/-- A function that is continuous and positive on a box with nonempty interior has a positive
integral over the box. -/
theorem setIntegral_Icc_pos {a b : Fin d → ℝ} (hab : ∀ i, a i < b i)
    (hg : ContinuousOn g (Icc a b)) (hpos : ∀ y ∈ Icc a b, 0 < g y) :
    0 < ∫ y in Icc a b, g y := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun y hy => (hpos y hy).le))
    hg.integrableOn_Icc,
    inter_eq_right.2 fun y hy => Function.mem_support.2 (hpos y hy).ne', Real.volume_Icc_pi,
    CanonicallyOrderedAdd.prod_pos]
  exact fun i _ => ENNReal.ofReal_pos.2 (sub_pos.2 (hab i))

end PhysicsMath.Mathematics
