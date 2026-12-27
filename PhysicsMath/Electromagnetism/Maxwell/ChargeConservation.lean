module

public import PhysicsMath.Electromagnetism.Maxwell.Gauge

/-!
# Charge conservation

A potential can make the action stationary only if the current is conserved: a variation
`a_μ = ∂_μ χ` does not change the field, so stationarity requires `∫ J^μ ∂_μ χ = 0`.

## Physical assumptions
- The principle of stationary action, `IsStationary`.

## Main results
- `IsStationary.integral_current_mul_partialDeriv`: `∂_μ J^μ = 0` in the weak sense, for a
  continuous current
- `IsStationary.partialDeriv_current`: `∂_μ J^μ = 0` at every event, for a `C¹` current
- `SolvesMaxwell.contDiff_current`: the current is `C¹` if the potential is `C³`

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §29, §30
-/

@[expose] public section

open MeasureTheory PhysicsMath.SpaceTime.Minkowski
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

/-- **Charge conservation** `∂_ν J^ν = 0`, for a continuously differentiable current. -/
theorem IsStationary.partialDeriv_current (h : IsStationary J A) (hJ : ContDiff ℝ 1 J)
    (x : FourVector) : ∑ ν, partialDeriv ν (fun y => J y ν) x = 0 := by
  have hJν : ∀ ν, ContDiff ℝ 1 fun y => J y ν := contDiff_pi.1 hJ
  have hcont : Continuous fun y => ∑ ν, partialDeriv ν (fun z => J z ν) y :=
    continuous_finsetSum _ fun ν _ => continuous_partialDeriv (hJν ν)
  refine eq_zero_of_integral_mul_eq_zero hcont (fun φ hφ hφs => ?_) x
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdJφ : ∀ ν, Integrable fun y => partialDeriv ν (fun z => J z ν) y * φ y := fun ν =>
    integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hJν ν)) hφ1.continuous hφs
  have hJdφ : ∀ ν, Integrable fun y => J y ν * partialDeriv ν φ y := fun ν =>
    integrable_mul_of_hasCompactSupport (hJν ν).continuous (continuous_partialDeriv hφ1)
      (hasCompactSupport_partialDeriv hφs)
  have h0 := h.integral_current_mul_partialDeriv hφ hφs
  rw [integral_finsetSum _ fun ν _ => hJdφ ν] at h0
  simp only [integral_mul_partialDeriv (hJν _) hφ1 hφs, Finset.sum_neg_distrib, neg_eq_zero]
    at h0
  simp only [mul_comm (φ _), Finset.sum_mul]
  rw [integral_finsetSum _ fun ν _ => hdJφ ν]
  exact h0

/-- The current of a `C³` solution is continuously differentiable. -/
theorem SolvesMaxwell.contDiff_current (h : SolvesMaxwell J A) (hA : ContDiff ℝ 3 A) :
    ContDiff ℝ 1 J := by
  refine contDiff_pi.2 fun ν => ?_
  have hsum : ContDiff ℝ 1 fun x => ∑ μ, partialDeriv μ (fun y => fieldStrengthUp A y μ ν) x :=
    ContDiff.sum fun μ _ =>
      contDiff_partialDeriv (contDiff_fieldStrengthUp (n := 2) hA μ ν)
  rwa [funext fun x => h.equation x ν] at hsum

end PhysicsMath.Electromagnetism.Maxwell
