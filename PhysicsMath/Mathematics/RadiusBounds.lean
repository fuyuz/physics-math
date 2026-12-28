module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import PhysicsMath.Mathematics.Radius

/-!
# Bounds and Gaussians for the Euclidean length

Pure analysis; no physical assumption is used.

## Main results
- `abs_dotProduct_sub_le`: `|(v - w)·n| ≤ |v| + |w|` for a unit vector `n`
- `radius_le_one_add_radiusSq`
- `integrable_exp_neg_radiusSq`
-/

@[expose] public section

open MeasureTheory Matrix Real Filter

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The component of a relative velocity along a unit vector is at most the sum of the
lengths. -/
theorem abs_dotProduct_sub_le {v w n : Fin d → ℝ} (hn : n ⬝ᵥ n = 1) :
    |(v - w) ⬝ᵥ n| ≤ radius v + radius w := by
  have h : ((v - w) ⬝ᵥ n) ^ 2 ≤ radiusSq (v - w) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (v - w) n
    have h1 : ∑ i, n i ^ 2 = 1 := by simpa only [dotProduct, sq] using hn
    rwa [h1, mul_one] at h
  refine (Real.abs_le_sqrt h).trans ?_
  have h2 := radius_add_le v (-w)
  rwa [radius_neg, ← sub_eq_add_neg] at h2

/-- A speed is at most one plus its square. -/
theorem radius_le_one_add_radiusSq (v : Fin d → ℝ) : radius v ≤ 1 + radiusSq v := by
  rw [← radius_sq]
  nlinarith [sq_nonneg (radius v - 1), radius_nonneg v]

/-- A Gaussian is integrable in the Euclidean length. -/
theorem integrable_exp_neg_radiusSq {b : ℝ} (hb : 0 < b) :
    Integrable fun x : Fin d → ℝ => rexp (-b * radiusSq x) := by
  have h : Integrable fun x : Fin d → ℝ => ∏ l, rexp (-b * x l ^ 2) :=
    Integrable.fintype_prod (f := fun _ : Fin d => fun y : ℝ => rexp (-b * y ^ 2))
      fun _ => integrable_exp_neg_mul_sq hb
  refine h.congr (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [← Real.exp_sum, radiusSq, Finset.mul_sum]

end PhysicsMath.Mathematics
