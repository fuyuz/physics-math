module

public import PhysicsMath.Electromagnetism.Maxwell.Coupling

/-!
# Charge conservation

A potential can make the action stationary only if the current is conserved: a variation
`a_μ = ∂_μ χ` does not change the field, so stationarity requires `∫ J^μ ∂_μ χ = 0`.

## Physical assumptions
- The principle of stationary action, `IsStationary`.

## Main results
- `IsStationary.integral_current_mul_partialDeriv`, `IsStationary.isConserved`: `∂_μ J^μ = 0` in
  the weak sense, for a continuous current
- `IsStationary.partialDeriv_current`: `∂_μ J^μ = 0` at every event, for a `C¹` current
- `SolvesMaxwell.contDiff_current`: the current is `C¹` if the potential is `C³`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §29, §30
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {A : Potential} {J : Current}

/-- **Charge conservation** in the weak sense: `∫ J^ν ∂_ν χ d⁴x = 0` for every smooth compactly
supported `χ`. -/
theorem IsStationary.integral_current_mul_partialDeriv (h : IsStationary J A)
    {χ : FourVector → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχs : HasCompactSupport χ) :
    ∫ x, ∑ ν, J x ν * partialDeriv ν χ x = 0 := by
  have ha : ContDiff ℝ ∞ (gradient χ) := contDiff_gradient (n := ∞) (by simpa using hχ)
  have has : HasCompactSupport (gradient χ) := by
    refine HasCompactSupport.of_support_subset_isCompact hχs fun x hx => ?_
    by_contra hmem
    refine hx (funext fun μ => ?_)
    simp [gradient, partialDeriv, fderiv_of_notMem_tsupport ℝ hmem]
  have ha1 : ContDiff ℝ 1 (gradient χ) := ha.of_le (by exact_mod_cast le_top)
  have h0 := (h.stationary _ ha has).unique
    (hasDerivAt_actionChange h.contDiff h.continuous_current ha1 has)
  have hχ2 : ContDiff ℝ 2 χ := hχ.of_le (WithTop.coe_le_coe.2 le_top)
  simp only [linearVariation, fieldStrength_gradient hχ2, mul_zero, Finset.sum_const_zero,
    zero_sub, integral_neg] at h0
  exact neg_eq_zero.1 h0.symm

/-- A potential can make the action stationary only if the charge is conserved. -/
theorem IsStationary.isConserved (h : IsStationary J A) : IsConserved J :=
  fun _ hχ hχs => h.integral_current_mul_partialDeriv hχ hχs

/-- **Charge conservation** `∂_ν J^ν = 0`, for a continuously differentiable current. -/
theorem IsStationary.partialDeriv_current (h : IsStationary J A) (hJ : ContDiff ℝ 1 J)
    (x : FourVector) : ∑ ν, partialDeriv ν (fun y => J y ν) x = 0 :=
  (isConserved_iff_partialDeriv hJ).1 h.isConserved x

/-- The current of a `C³` solution is continuously differentiable. -/
theorem SolvesMaxwell.contDiff_current (h : SolvesMaxwell J A) (hA : ContDiff ℝ 3 A) :
    ContDiff ℝ 1 J := by
  refine contDiff_pi.2 fun ν => ?_
  have hsum : ContDiff ℝ 1 fun x => ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x :=
    ContDiff.sum fun μ _ =>
      contDiff_partialDeriv (contDiff_fieldStrengthUp (n := 2) hA μ ν)
  rwa [funext fun x => h.equation x ν] at hsum

end PhysicsMath.Electromagnetism.Maxwell
