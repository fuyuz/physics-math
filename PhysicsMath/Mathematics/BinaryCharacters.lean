module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# The characters of `(ZMod 2)ⁿ`

The character `a ↦ (-1)^a` of `ZMod 2` and the orthogonality of the characters `y ↦ (-1)^(x·y)` of
`(ZMod 2)ⁿ`.

## Main results
- `sum_signChar_dotProduct`: `∑ y, (-1)^(x·y)` is `2ⁿ` for `x = 0` and vanishes otherwise
-/

@[expose] public section

open scoped ComplexConjugate

namespace PhysicsMath.Mathematics

/-- The character `a ↦ (-1)^a` of `ZMod 2`. -/
noncomputable def signChar : AddChar (ZMod 2) ℂ := AddChar.zmodChar 2 (ζ := -1) (by norm_num)

/-- `(-1)^0 = 1`, and `(-1)^1 = -1`. -/
theorem signChar_apply (a : ZMod 2) : signChar a = if a = 0 then 1 else -1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h a with rfl | rfl
  · simp
  · rw [ite_eq_right (by decide), signChar, AddChar.zmodChar_apply, ZMod.val_one, pow_one]

/-- The values of `signChar` have modulus one. -/
theorem norm_signChar (a : ZMod 2) : ‖signChar a‖ = 1 := by
  rw [signChar_apply]
  split <;> simp

/-- The values of `signChar` are real. -/
theorem conj_signChar (a : ZMod 2) : conj (signChar a) = signChar a := by
  rw [signChar_apply]
  split <;> simp

/-- **Orthogonality of the characters of `(ZMod 2)ⁿ`**. -/
theorem sum_signChar_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ZMod 2) :
    ∑ y : ι → ZMod 2, signChar (x ⬝ᵥ y) = if x = 0 then (2 : ℂ) ^ Fintype.card ι else 0 := by
  split_ifs with h
  · simp [h]
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp h
  set χ : AddChar (ι → ZMod 2) ℂ := signChar.compAddMonoidHom
    (AddMonoidHom.mk' (fun y => x ⬝ᵥ y) (dotProduct_add x)) with hχ
  have hne : χ ≠ 0 := by
    intro h0
    have h1 : χ (Pi.single i 1) = 1 := by rw [h0, AddChar.zero_apply]
    change signChar (x ⬝ᵥ Pi.single i 1) = 1 at h1
    rw [dotProduct_single_one, signChar_apply, ite_eq_right hi] at h1
    norm_num at h1
  exact (AddChar.sum_eq_zero_iff_ne_zero (ψ := χ)).mpr hne

end PhysicsMath.Mathematics
