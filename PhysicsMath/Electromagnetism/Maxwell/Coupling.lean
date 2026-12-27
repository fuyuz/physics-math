module

public import PhysicsMath.Electromagnetism.Maxwell.Gauge

/-!
# The coupling to charges and charge conservation

The term `J^μ A_μ` of the action is not itself gauge invariant: under `A_μ → A_μ + ∂_μ χ` it
changes by `∫ J^μ ∂_μ χ d⁴x`. This file shows that it is unchanged for every compactly supported
`χ` exactly when the charge is conserved. No physical assumption is used.

## Main definitions
- `IsConserved J`: `∫ J^μ ∂_μ χ d⁴x = 0` for all smooth compactly supported `χ`, which is
  `∂_μ J^μ = 0` in the weak sense

## Main results
- `gaugeInvariant_coupling_iff_isConserved`: the action of `J^μ A_μ` is gauge invariant ↔
  `IsConserved J`
- `isConserved_iff_partialDeriv`: for a `C¹` current, `IsConserved J` ↔ `∂_μ J^μ = 0` everywhere

## References
- L. D. Landau, E. M. Lifshitz, *The Classical Theory of Fields*, §29
-/

@[expose] public section

open MeasureTheory PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open scoped ContDiff

namespace PhysicsMath.Electromagnetism.Maxwell

variable {J : Current}

/-- **Charge conservation** in the weak sense: `∫ J^μ ∂_μ χ d⁴x = 0` for every smooth compactly
supported `χ`. The definition is meant for continuous currents: the Lean integral of a
non-integrable function is zero. -/
def IsConserved (J : Current) : Prop :=
  ∀ χ : FourVector → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
    ∫ x, ∑ μ, J x μ * partialDeriv μ χ x = 0

/-- Under `A_μ → A_μ + ∂_μ χ` the term `J^μ A_μ` of the action changes by `∫ J^μ ∂_μ χ d⁴x`. -/
theorem integral_coupling_gauge_sub (J : Current) (A : Potential) (χ : FourVector → ℝ) :
    ∫ x, ((∑ μ, J x μ * (A + gradient χ) x μ) - ∑ μ, J x μ * A x μ)
      = ∫ x, ∑ μ, J x μ * partialDeriv μ χ x := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [gradient, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_sub_cancel_left]

/-- **Gauge invariance of the coupling is charge conservation**: the action of `J^μ A_μ` is
unchanged under every gauge transformation with smooth compactly supported `χ` if and only if the
charge is conserved. This holds at every potential `A`. -/
theorem gaugeInvariant_coupling_iff_isConserved (J : Current) (A : Potential) :
    (∀ χ : FourVector → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
        ∫ x, ((∑ μ, J x μ * (A + gradient χ) x μ) - ∑ μ, J x μ * A x μ) = 0)
      ↔ IsConserved J := by
  simp only [IsConserved, integral_coupling_gauge_sub]

/-- Integration by parts: `∫ J^μ ∂_μ φ = -∫ (∂_μ J^μ) φ` for a `C¹` current and a compactly
supported `C¹` function `φ`. -/
theorem integral_current_mul_partialDeriv (hJ : ContDiff ℝ 1 J) {φ : FourVector → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφs : HasCompactSupport φ) :
    ∫ x, ∑ ν, J x ν * partialDeriv ν φ x
      = -∫ x, φ x * ∑ ν, partialDeriv ν (fun y => J y ν) x := by
  have hJν : ∀ ν, ContDiff ℝ 1 fun y => J y ν := contDiff_pi.1 hJ
  have hdJφ : ∀ ν, Integrable fun y => partialDeriv ν (fun z => J z ν) y * φ y := fun ν =>
    integrable_mul_of_hasCompactSupport (continuous_partialDeriv (hJν ν)) hφ.continuous hφs
  have hJdφ : ∀ ν, Integrable fun y => J y ν * partialDeriv ν φ y := fun ν =>
    integrable_mul_of_hasCompactSupport (hJν ν).continuous (continuous_partialDeriv hφ)
      (hasCompactSupport_partialDeriv hφs)
  simp only [mul_comm (φ _), Finset.sum_mul]
  rw [integral_finsetSum _ fun ν _ => hJdφ ν, integral_finsetSum _ fun ν _ => hdJφ ν]
  simp only [integral_mul_partialDeriv (hJν _) hφ hφs, Finset.sum_neg_distrib]

/-- For a continuously differentiable current, charge conservation means `∂_μ J^μ = 0` at every
event. -/
theorem isConserved_iff_partialDeriv (hJ : ContDiff ℝ 1 J) :
    IsConserved J ↔ ∀ x, ∑ ν, partialDeriv ν (fun y => J y ν) x = 0 := by
  constructor
  · intro h x
    have hcont : Continuous fun y => ∑ ν, partialDeriv ν (fun z => J z ν) y :=
      continuous_finsetSum _ fun ν _ => continuous_partialDeriv (contDiff_pi.1 hJ ν)
    refine eq_zero_of_integral_mul_eq_zero hcont (fun φ hφ hφs => ?_) x
    have h0 := h φ hφ hφs
    rwa [integral_current_mul_partialDeriv hJ (hφ.of_le (by exact_mod_cast le_top)) hφs,
      neg_eq_zero] at h0
  · intro h χ hχ hχs
    rw [integral_current_mul_partialDeriv hJ (hχ.of_le (by exact_mod_cast le_top)) hχs]
    simp only [h, mul_zero, integral_zero, neg_zero]

end PhysicsMath.Electromagnetism.Maxwell
