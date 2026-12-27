module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Exponentials of operators

Pure analysis; no physical assumption is used.

## Main results
- `exp_apply_of_apply_eq_smul`: `exp X v = exp c • v` if `X v = c • v`
- `exp_add_sub_exp`: **Duhamel's formula**
  `exp (X + Y) - exp X = ∫ s in 0..1, exp (s (X + Y)) Y exp ((1 - s) X)`
- `hasDerivAt_exp_add_smul`: the derivative of `exp (X + ε Y)` at `ε = 0`
-/

@[expose] public section

open NormedSpace intervalIntegral
open scoped Topology

namespace PhysicsMath.Mathematics

section Eigenvector

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H]

/-- An eigenvector of `X` is an eigenvector of `exp X`. -/
theorem exp_apply_of_apply_eq_smul {X : H →L[ℂ] H} {v : H} {c : ℂ} (h : X v = c • v) :
    exp X v = Complex.exp c • v := by
  have hpow : ∀ n : ℕ, (X ^ n) v = c ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_apply_eq_comp, h, map_smul, ih, smul_smul, ← pow_succ']
  have h1 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • X ^ n) v) (exp X v) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) X).mapL (ContinuousLinearMap.apply ℂ H v)
  have h2 : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • c ^ n) • v) (exp c • v) :=
    (exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique (h2.congr_fun fun n => ?_)
  rw [smul_apply, hpow, smul_smul, smul_eq_mul]

end Eigenvector

section Duhamel

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

/-- **Duhamel's formula**:
`exp (X + Y) - exp X = ∫ s in 0..1, exp (s (X + Y)) Y exp ((1 - s) X)`. -/
theorem exp_add_sub_exp (X Y : 𝔸) :
    exp (X + Y) - exp X
      = ∫ s in (0 : ℝ)..1, exp (s • (X + Y)) * Y * exp ((1 - s) • X) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => exp (s • (X + Y)) * exp ((1 - s) • X))
      (exp (s • (X + Y)) * Y * exp ((1 - s) • X)) s := by
    intro s
    have h1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (X + Y) s
    have h2 := (hasDerivAt_exp_smul_const' (𝕂 := ℝ) X (1 - s)).scomp s
      ((hasDerivAt_id s).const_sub 1)
    refine (h1.mul h2).congr_deriv ?_
    simp only [Function.comp_apply, neg_smul, one_smul]
    noncomm_ring
  have hc : Continuous fun s : ℝ => exp (s • (X + Y)) * Y * exp ((1 - s) • X) := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have := NormedSpace.exp_continuous (𝔸 := 𝔸)
    fun_prop
  rw [integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable _ _)]
  simp

/-- **The derivative of the exponential**:
`d/dε exp (X + ε Y) = ∫ s in 0..1, exp (s X) Y exp ((1 - s) X)` at `ε = 0`. -/
theorem hasDerivAt_exp_add_smul (X Y : 𝔸) :
    HasDerivAt (fun ε : ℝ => exp (X + ε • Y))
      (∫ s in (0 : ℝ)..1, exp (s • X) * Y * exp ((1 - s) • X)) 0 := by
  set F : ℝ → 𝔸 := fun ε =>
    ∫ s in (0 : ℝ)..1, exp (s • (X + ε • Y)) * Y * exp ((1 - s) • X) with hF
  have hFc : Continuous F := by
    let +nondep : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
    have := NormedSpace.exp_continuous (𝔸 := 𝔸)
    exact continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
  have hF0 : F 0 = ∫ s in (0 : ℝ)..1, exp (s • X) * Y * exp ((1 - s) • X) := by
    simp [hF]
  rw [← hF0, hasDerivAt_iff_tendsto_slope]
  refine (hFc.continuousAt.continuousWithinAt (s := {0}ᶜ)).tendsto.congr' ?_
  refine eventually_nhdsWithin_of_forall fun ε (hε : ε ≠ 0) => ?_
  have h : exp (X + ε • Y) - exp X = ε • F ε := by
    rw [exp_add_sub_exp, hF, ← intervalIntegral.integral_smul]
    refine integral_congr fun s _ => ?_
    simp
  rw [slope_def_module]
  simp [h, hε]

end Duhamel

/-- A function that differs from `g 0 + ε L` by at most `K ε²` has the derivative `L` at `0`. -/
theorem hasDerivAt_of_abs_sub_le_sq {g : ℝ → ℝ} {L K : ℝ}
    (h : ∀ ε, |g ε - g 0 - ε * L| ≤ K * ε ^ 2) : HasDerivAt g L 0 := by
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound K (Filter.Eventually.of_forall fun ε => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub (0 : ℝ) one_lt_two)
  simpa [sq_abs] using h ε

/-- The same when the bound holds near `0` only. -/
theorem hasDerivAt_of_eventually_abs_sub_le_sq {g : ℝ → ℝ} {L K : ℝ}
    (h : ∀ᶠ ε in 𝓝 0, |g ε - g 0 - ε * L| ≤ K * ε ^ 2) : HasDerivAt g L 0 := by
  rw [hasDerivAt_iff_isLittleO]
  refine (Asymptotics.IsBigO.of_bound K (h.mono fun ε hε => ?_)).trans_isLittleO
    (Asymptotics.isLittleO_pow_sub_sub (0 : ℝ) one_lt_two)
  simpa [sq_abs] using hε

end PhysicsMath.Mathematics
