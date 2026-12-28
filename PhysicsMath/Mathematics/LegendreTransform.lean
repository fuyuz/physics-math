module

public import Mathlib.Data.EReal.Operations
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# The Legendre transform and its symmetry

The transform `I(s) = sup_l (l s - e(l))` of a function `e`, with values in the extended real
numbers, and what a symmetry `e(-A - l) = e(l)` of `e` implies for it. Pure mathematics; no
physical assumption is used.

## Main definitions
- `legendre e`, `legendreMulti e` for a function of several variables

## Main results
- `legendre_nonneg`
- `legendre_neg_of_symmetric`: `I(-s) = I(s) + A s`

## References
- R. T. Rockafellar, *Convex Analysis* (1970), §12
-/

@[expose] public section

open Matrix

namespace PhysicsMath.Mathematics

/-- **The Legendre transform** `sup_l (l s - e l)`. -/
noncomputable def legendre (e : ℝ → ℝ) (s : ℝ) : EReal := ⨆ l : ℝ, ((l * s - e l : ℝ) : EReal)

/-- The Legendre transform `sup_l (l ⬝ s - e l)` of a function of several variables. -/
noncomputable def legendreMulti {κ : Type*} [Fintype κ] (e : (κ → ℝ) → ℝ) (s : κ → ℝ) : EReal :=
  ⨆ l : κ → ℝ, ((l ⬝ᵥ s - e l : ℝ) : EReal)

theorem le_legendre (e : ℝ → ℝ) (s l : ℝ) : ((l * s - e l : ℝ) : EReal) ≤ legendre e s :=
  le_iSup (fun l : ℝ => ((l * s - e l : ℝ) : EReal)) l

/-- The transform of a function with `e 0 = 0` is nonnegative. -/
theorem legendre_nonneg {e : ℝ → ℝ} (h0 : e 0 = 0) (s : ℝ) : 0 ≤ legendre e s := by
  refine le_of_eq_of_le ?_ (le_legendre e s 0)
  rw [h0, zero_mul, sub_zero, EReal.coe_zero]

/-- A comparison of two suprema that differ by the constant `c`. -/
private theorem iSup_coe_eq_add {α : Type*} {f g : α → ℝ} {c : ℝ} (σ : α → α)
    (hfg : ∀ a, f a = g (σ a) + c) (hgf : ∀ a, g a + c = f (σ a)) :
    ⨆ a, (f a : EReal) = (⨆ a, (g a : EReal)) + c := by
  apply le_antisymm
  · refine iSup_le fun a => ?_
    rw [hfg a, EReal.coe_add]
    exact add_le_add_left (le_iSup (fun a => (g a : EReal)) (σ a)) _
  · rw [← EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c))]
    refine iSup_le fun a => ?_
    rw [EReal.le_sub_iff_add_le (Or.inl (EReal.coe_ne_bot c)) (Or.inl (EReal.coe_ne_top c)),
      ← EReal.coe_add, hgf a]
    exact le_iSup (fun a => (f a : EReal)) (σ a)

/-- **The symmetry `e(-A - l) = e(l)` becomes `I(-s) = I(s) + A s`** for the Legendre
transform. -/
theorem legendre_neg_of_symmetric {e : ℝ → ℝ} {A : ℝ} (h : ∀ l, e (-A - l) = e l) (s : ℝ) :
    legendre e (-s) = legendre e s + ((A * s : ℝ) : EReal) := by
  refine iSup_coe_eq_add (fun l => -A - l) (fun l => ?_) fun l => ?_
  · rw [h]; ring
  · rw [h]; ring

/-- The symmetry for several variables: `I(-s) = I(s) + A ⬝ s`. -/
theorem legendreMulti_neg_of_symmetric {κ : Type*} [Fintype κ] {e : (κ → ℝ) → ℝ} {A : κ → ℝ}
    (h : ∀ l, e (-A - l) = e l) (s : κ → ℝ) :
    legendreMulti e (-s) = legendreMulti e s + ((A ⬝ᵥ s : ℝ) : EReal) := by
  refine iSup_coe_eq_add (fun l => -A - l) (fun l => ?_) fun l => ?_
  · simp only [h, sub_dotProduct, neg_dotProduct, dotProduct_neg]; ring
  · simp only [h, sub_dotProduct, neg_dotProduct, dotProduct_neg]; ring

end PhysicsMath.Mathematics
