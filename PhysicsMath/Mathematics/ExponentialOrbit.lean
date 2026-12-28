module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The curve `t ↦ exp (t T) φ`

The orbit of a vector under the one-parameter group of a bounded operator. Pure mathematics; no
physical assumption is used.

## Main results
- `hasDerivAt_exp_apply`: its derivative is `exp (t T) (T φ)`
- `exp_apply_eq_iff`: the group leaves `φ` invariant exactly if `T φ = 0`
-/

@[expose] public section

open NormedSpace

namespace PhysicsMath.Mathematics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The derivative of `t ↦ exp (t T) φ`. -/
theorem hasDerivAt_exp_apply (T : E →L[ℝ] E) (φ : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => exp (s • T) φ) (exp (t • T) (T φ)) t :=
  ((ContinuousLinearMap.apply ℝ E φ).hasFDerivAt).comp_hasDerivAt t
    (hasDerivAt_exp_smul_const T t)

/-- A generator leaves `φ` invariant exactly if it annihilates it. -/
theorem exp_apply_eq_iff (T : E →L[ℝ] E) (φ : E) :
    (∀ t : ℝ, exp (t • T) φ = φ) ↔ T φ = 0 := by
  constructor
  · intro h
    have h1 := hasDerivAt_exp_apply T φ 0
    have h2 : HasDerivAt (fun s : ℝ => exp (s • T) φ) 0 0 := by
      simpa only [h] using hasDerivAt_const (0 : ℝ) φ
    have h3 := h1.unique h2
    rwa [zero_smul, exp_zero, one_apply_eq_self] at h3
  · intro h t
    have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • T) φ) 0 s := fun s => by
      simpa only [h, map_zero] using hasDerivAt_exp_apply T φ s
    have hc := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
      (fun s => (hd s).deriv) t 0
    rwa [zero_smul, exp_zero, one_apply_eq_self] at hc

end PhysicsMath.Mathematics
