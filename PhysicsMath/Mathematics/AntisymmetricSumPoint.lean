module

public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-!
# An antisymmetric double sum against the indicator of a point

## Main results
- `sum_sum_indicator_sub_mul_antisymm`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- For an antisymmetric `T`, the sum of `(δ_ik - δ_jk) T_ij` over all pairs is `2 ∑_j T_kj`. -/
theorem sum_sum_indicator_sub_mul_antisymm {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (T : ι → ι → R) (h : ∀ i j, T j i = -T i j) (k : ι) :
    ∑ i, ∑ j, ((if i = k then (1 : R) else 0) - (if j = k then 1 else 0)) * T i j
      = 2 * ∑ j, T k j := by
  have h1 : ∑ i, ∑ j, (if i = k then (1 : R) else 0) * T i j = ∑ j, T k j := by
    simp [ite_mul]
  have h2 : ∑ i, ∑ j, (if j = k then (1 : R) else 0) * T i j = -∑ j, T k j := by
    simp [ite_mul, ← Finset.sum_neg_distrib, h k]
  simp only [sub_mul, Finset.sum_sub_distrib, h1, h2]
  ring

end PhysicsMath.Mathematics
