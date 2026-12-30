module

public import Mathlib.NumberTheory.ZetaValues

/-!
# Sums of inverse powers of the odd numbers

`∑_{p odd} p^{-2} = π²/8` and `∑_{p odd} p^{-4} = π⁴/96`, from the values of the zeta function at
`2` and `4`. Pure mathematics; no physical assumption is used.

## Main results
- `hasSum_inv_sq_odd`, `hasSum_inv_pow_four_odd`
-/

@[expose] public section

open Real

namespace PhysicsMath.Mathematics

/-- `∑_{p odd} p^{-2} = π²/8`. -/
theorem hasSum_inv_sq_odd :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 2) (π ^ 2 / 8) := by
  have h := hasSum_zeta_two
  have he : HasSum (fun k : ℕ => 1 / (((2 * k : ℕ)) : ℝ) ^ 2) (π ^ 2 / 24) := by
    have h1 := h.mul_left (1 / 4)
    rw [show 1 / 4 * (π ^ 2 / 6) = π ^ 2 / 24 by ring] at h1
    refine h1.congr_fun fun k => ?_
    push_cast
    ring
  have hs : Summable fun k : ℕ => 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 2 :=
    h.summable.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
      simp only at hab
      omega
  have h2 := (he.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 2) hs.hasSum).unique h
  have h3 : ∑' k : ℕ, 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 2 = π ^ 2 / 8 := by linarith
  have h4 := hs.hasSum
  rw [h3] at h4
  refine h4.congr_fun fun k => ?_
  push_cast
  ring

/-- `∑_{p odd} p^{-4} = π⁴/96`. -/
theorem hasSum_inv_pow_four_odd :
    HasSum (fun k : ℕ => 1 / (2 * (k : ℝ) + 1) ^ 4) (π ^ 4 / 96) := by
  have h := hasSum_zeta_four
  have he : HasSum (fun k : ℕ => 1 / (((2 * k : ℕ)) : ℝ) ^ 4) (π ^ 4 / 1440) := by
    have h1 := h.mul_left (1 / 16)
    rw [show 1 / 16 * (π ^ 4 / 90) = π ^ 4 / 1440 by ring] at h1
    refine h1.congr_fun fun k => ?_
    push_cast
    ring
  have hs : Summable fun k : ℕ => 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 4 :=
    h.summable.comp_injective (i := fun k => 2 * k + 1) fun a b hab => by
      simp only at hab
      omega
  have h2 := (he.even_add_odd (f := fun n : ℕ => 1 / (n : ℝ) ^ 4) hs.hasSum).unique h
  have h3 : ∑' k : ℕ, 1 / (((2 * k + 1 : ℕ)) : ℝ) ^ 4 = π ^ 4 / 96 := by linarith
  have h4 := hs.hasSum
  rw [h3] at h4
  refine h4.congr_fun fun k => ?_
  push_cast
  ring

end PhysicsMath.Mathematics
