module

public import Mathlib.Algebra.QuadraticDiscriminant
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Weighted square integrals of vector fields

`∫ ρ |u|²` for a positive continuous weight `ρ` and compactly supported continuous fields `u` on
`ℝ³`: it is nonnegative, positive for `u ≠ 0`, and obeys the Cauchy–Schwarz inequality. Pure
analysis; no physical assumption is used.

## Main results
- `integral_weight_dotProduct_self_nonneg`, `integral_weight_dotProduct_self_pos`
- `sq_two_mul_integral_weight_le`
-/

@[expose] public section

open Matrix MeasureTheory

namespace PhysicsMath.Mathematics

variable {ρ : (Fin 3 → ℝ) → ℝ}

theorem integral_weight_dotProduct_self_nonneg (hρ : ∀ x, 0 < ρ x) (u : (Fin 3 → ℝ) → Fin 3 → ℝ) :
    0 ≤ ∫ x, ρ x * (u x ⬝ᵥ u x) :=
  integral_nonneg fun x =>
    mul_nonneg (hρ x).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem integral_weight_dotProduct_self_pos (hρc : Continuous ρ) (hρ : ∀ x, 0 < ρ x)
    {u : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : Continuous u) (hus : HasCompactSupport u) (hne : u ≠ 0) :
    0 < ∫ x, ρ x * (u x ⬝ᵥ u x) := by
  have hc : Continuous fun x => ρ x * (u x ⬝ᵥ u x) :=
    hρc.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp hu).mul ((continuous_apply i).comp hu))
  obtain ⟨x, hx⟩ := Function.ne_iff.1 hne
  refine integral_pos_of_integrable_nonneg_ne_zero (x := x) hc
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.intro hus fun y hy => by
      rw [image_eq_zero_of_notMem_tsupport hy, zero_dotProduct, mul_zero]))
    (fun y => mul_nonneg (hρ y).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)) ?_
  exact mul_ne_zero (hρ x).ne' fun h => hx (dotProduct_self_eq_zero.1 h)

/-- Cauchy–Schwarz with the weight `ρ`. -/
theorem sq_two_mul_integral_weight_le (hρc : Continuous ρ) (hρ : ∀ x, 0 < ρ x)
    {u v : (Fin 3 → ℝ) → Fin 3 → ℝ} (hu : Continuous u) (hv : Continuous v)
    (hus : HasCompactSupport u) (hvs : HasCompactSupport v) :
    (2 * ∫ x, ρ x * (u x ⬝ᵥ v x)) ^ 2
      ≤ 4 * (∫ x, ρ x * (u x ⬝ᵥ u x)) * ∫ x, ρ x * (v x ⬝ᵥ v x) := by
  have int : ∀ {a b : (Fin 3 → ℝ) → Fin 3 → ℝ}, Continuous a → Continuous b →
      HasCompactSupport a → Integrable fun x => ρ x * (a x ⬝ᵥ b x) := by
    intro a b ha hb has
    refine (hρc.mul (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ha).mul ((continuous_apply i).comp hb)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.intro has fun x hx => ?_)
    show ρ x * (a x ⬝ᵥ b x) = 0
    rw [image_eq_zero_of_notMem_tsupport hx, zero_dotProduct, mul_zero]
  have key : ∀ c : ℝ, 0 ≤ (∫ x, ρ x * (u x ⬝ᵥ u x)) * (c * c)
      + (-2 * ∫ x, ρ x * (u x ⬝ᵥ v x)) * c + ∫ x, ρ x * (v x ⬝ᵥ v x) := by
    intro c
    have h0 : 0 ≤ ∫ x, ρ x * ((v x - c • u x) ⬝ᵥ (v x - c • u x)) :=
      integral_nonneg fun x =>
        mul_nonneg (hρ x).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
    have e : ∀ x, ρ x * ((v x - c • u x) ⬝ᵥ (v x - c • u x))
        = c * c * (ρ x * (u x ⬝ᵥ u x)) + -2 * c * (ρ x * (u x ⬝ᵥ v x))
          + ρ x * (v x ⬝ᵥ v x) := by
      intro x
      simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        dotProduct_comm (v x) (u x)]
      ring
    have i12 : Integrable fun x =>
        c * c * (ρ x * (u x ⬝ᵥ u x)) + -2 * c * (ρ x * (u x ⬝ᵥ v x)) :=
      ((int hu hu hus).const_mul _).add ((int hu hv hus).const_mul _)
    simp only [e] at h0
    rw [integral_add i12 (int hv hv hvs),
      integral_add ((int hu hu hus).const_mul _) ((int hu hv hus).const_mul _),
      integral_const_mul, integral_const_mul] at h0
    linear_combination h0
  have := discrim_le_zero key
  rw [discrim] at this
  linear_combination this

end PhysicsMath.Mathematics
