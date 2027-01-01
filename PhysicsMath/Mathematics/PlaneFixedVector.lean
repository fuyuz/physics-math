module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Prod
public import Mathlib.Analysis.Normed.Operator.Mul

/-!
# Fixed vectors of a linear map of the plane

A linear map `T` of `ℂ²` has a fixed vector `y ≠ 0` if and only if the determinant of `T - 1`
vanishes. Here this determinant is written in the entries of `T`, as a function of `T` that is
continuous and differentiable. Pure mathematics; no physical assumption is used.

## Main definitions
- `fixedVectorDet T`: the determinant of `T - 1`

## Main results
- `fixedVectorDet_eq_zero_iff`: **it vanishes exactly if `T` has a fixed vector**
- `differentiable_fixedVectorDet`
-/

@[expose] public section

namespace PhysicsMath.Mathematics

/-- The determinant of `T - 1` for a linear map `T` of `ℂ²`. -/
noncomputable def fixedVectorDet (T : ℂ × ℂ →L[ℂ] ℂ × ℂ) : ℂ :=
  ((T (1, 0)).1 - 1) * ((T (0, 1)).2 - 1) - (T (0, 1)).1 * (T (1, 0)).2

theorem differentiable_fixedVectorDet : Differentiable ℂ fixedVectorDet := by
  have h : ∀ y, Differentiable ℂ fun T : ℂ × ℂ →L[ℂ] ℂ × ℂ => T y := fun y =>
    (ContinuousLinearMap.apply ℂ (ℂ × ℂ) y).differentiable
  exact (((h _).fst.sub_const 1).mul ((h _).snd.sub_const 1)).sub ((h _).fst.mul (h _).snd)

/-- The images of the two unit vectors determine the map. -/
theorem apply_eq_fst_mul_add (T : ℂ × ℂ →L[ℂ] ℂ × ℂ) (y : ℂ × ℂ) :
    T y = ((T (1, 0)).1 * y.1 + (T (0, 1)).1 * y.2, (T (1, 0)).2 * y.1 + (T (0, 1)).2 * y.2) := by
  have h : y = y.1 • ((1, 0) : ℂ × ℂ) + y.2 • ((0, 1) : ℂ × ℂ) := by
    ext <;> simp
  conv_lhs => rw [h, map_add, map_smul, map_smul]
  ext
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    ring

/-- **A linear map of the plane has a fixed vector exactly if the determinant of `T - 1`
vanishes.** -/
theorem fixedVectorDet_eq_zero_iff (T : ℂ × ℂ →L[ℂ] ℂ × ℂ) :
    fixedVectorDet T = 0 ↔ ∃ y, y ≠ 0 ∧ T y = y := by
  have key : ∀ y, T y = y ↔ ((T (1, 0)).1 - 1) * y.1 + (T (0, 1)).1 * y.2 = 0
      ∧ (T (1, 0)).2 * y.1 + ((T (0, 1)).2 - 1) * y.2 = 0 := fun y => by
    rw [apply_eq_fst_mul_add, Prod.ext_iff]
    exact and_congr ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
      ⟨fun h => by linear_combination h, fun h => by linear_combination h⟩
  simp only [key, fixedVectorDet]
  generalize (T (1, 0)).1 - 1 = p
  generalize (T (0, 1)).2 - 1 = s
  generalize (T (0, 1)).1 = q
  generalize (T (1, 0)).2 = r
  constructor
  · intro h
    by_cases h1 : p = 0 ∧ q = 0
    · by_cases h2 : r = 0 ∧ s = 0
      · exact ⟨(1, 0), by simp, by simp [h1.1, h2.1]⟩
      · refine ⟨(s, -r), fun h3 => h2 ?_, by simp [h1.1, h1.2], by ring⟩
        have h4 := Prod.ext_iff.1 h3
        exact ⟨neg_eq_zero.1 h4.2, h4.1⟩
    · refine ⟨(q, -p), fun h3 => h1 ?_, by ring, by linear_combination -h⟩
      have h4 := Prod.ext_iff.1 h3
      exact ⟨neg_eq_zero.1 h4.2, h4.1⟩
  · rintro ⟨y, hy, h1, h2⟩
    by_contra h
    refine hy (Prod.ext ?_ ?_)
    · exact (mul_eq_zero.1 (by linear_combination s * h1 - q * h2 :
        (p * s - q * r) * y.1 = 0)).resolve_left h
    · exact (mul_eq_zero.1 (by linear_combination p * h2 - r * h1 :
        (p * s - q * r) * y.2 = 0)).resolve_left h

end PhysicsMath.Mathematics
