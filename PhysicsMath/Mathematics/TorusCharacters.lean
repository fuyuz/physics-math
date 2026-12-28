module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.MeasureTheory.Function.L2Space
public import PhysicsMath.Mathematics.TorusTranslation

/-!
# The characters of a torus in `L²`

Mathlib's `mFourierLp` lives in `L²` for a measure on the circle that is only available inside
its file. Here the same facts are stated for the `volume` of the torus. Pure mathematics; no
physical assumption is used.

## Main results
- `inner_torusCharacter`: the characters are orthonormal
- `span_torusCharacter_closure_eq_top`: their span is dense
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.Mathematics

variable {d : Type*} [Fintype d]

/-- The character `θ ↦ e^{2πi n·θ}` as an element of `L²`. -/
noncomputable def torusCharacter (n : d → ℤ) : Lp ℂ 2 (volume : Measure (UnitAddTorus d)) :=
  ContinuousMap.toLp 2 volume ℂ (mFourier n)

theorem coeFn_torusCharacter (n : d → ℤ) : torusCharacter n =ᵐ[volume] mFourier n :=
  ContinuousMap.coeFn_toLp volume (mFourier n)

theorem inner_torusCharacter [DecidableEq d] (m n : d → ℤ) :
    ⟪torusCharacter m, torusCharacter n⟫_ℂ = if m = n then 1 else 0 := by
  have h : ⟪torusCharacter m, torusCharacter n⟫_ℂ = ∫ x, mFourier (-m + n) x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_torusCharacter m, coeFn_torusCharacter n] with x h1 h2
    rw [h1, h2, RCLike.inner_apply, mFourier_add, mFourier_neg, mul_comm]
  simp only [h, integral_mFourier, neg_add_eq_zero]

theorem span_torusCharacter_closure_eq_top :
    (Submodule.span ℂ (Set.range (torusCharacter (d := d)))).topologicalClosure = ⊤ := by
  convert! (ContinuousMap.toLp_denseRange ℂ (volume : Measure (UnitAddTorus d)) ℂ
    ENNReal.ofNat_ne_top).topologicalClosure_map_submodule
    (span_mFourier_closure_eq_top (d := d))
  rw [Submodule.map_span, ContinuousLinearMap.coe_coe, ← Set.range_comp]
  rfl

end PhysicsMath.Mathematics
