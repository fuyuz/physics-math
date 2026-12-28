module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Products of centred Gaussian measures

The product of `d` centred Gaussian measures has the density `∏ᵢ` of the one-dimensional densities,
and mixing two independent Gaussian vectors, `a v + c ξ`, gives again a Gaussian vector. Pure
probability theory; no physical assumption is used.

## Main results
- `pi_gaussianReal_eq_withDensity`
- `measurePreserving_gaussian_mix`: `a v + c ξ` has variance `s` if `a² s + c² h = s`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysicsMath.Mathematics

variable {d : ℕ}

/-- The density of a product of centred Gaussian measures. -/
theorem pi_gaussianReal_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 v)
      = volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : Fin d → ℝ => ∏ i, gaussianPDFReal 0 v (x i)) :=
    Integrable.fintype_prod fun _ => integrable_gaussianPDFReal 0 v
  have h1 : ∫ x in Set.univ.pi s, ∏ i, gaussianPDFReal 0 v (x i)
      = ∏ i, ∫ y in s i, gaussianPDFReal 0 v y := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun i => volume.restrict (s i))
      (fun _ => gaussianPDFReal 0 v)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => gaussianPDFReal_nonneg _ _ _), h1,
    ENNReal.ofReal_prod_of_nonneg fun i _ =>
      integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun i _ => (gaussianReal_apply_eq_integral 0 hv (s i)).symm

/-- **Mixing Gaussian vectors**: if `v` and `ξ` are independent centred Gaussian vectors with
variances `s` and `h` per component and `a² s + c² h = s`, then `a v + c ξ` has variance `s`. -/
theorem measurePreserving_gaussian_mix {s h : ℝ≥0} {a c : ℝ} (hac : a ^ 2 * s + c ^ 2 * h = s) :
    MeasurePreserving (fun p : (Fin d → ℝ) × (Fin d → ℝ) => a • p.1 + c • p.2)
      ((Measure.pi fun _ => gaussianReal 0 s).prod (Measure.pi fun _ => gaussianReal 0 h))
      (Measure.pi fun _ => gaussianReal 0 s) := by
  have h1 : MeasurePreserving (fun p : ℝ × ℝ => a * p.1 + c * p.2)
      ((gaussianReal 0 s).prod (gaussianReal 0 h)) (gaussianReal 0 s) := by
    refine ⟨by fun_prop, ?_⟩
    have h2 : (fun p : ℝ × ℝ => a * p.1 + c * p.2)
        = (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (a * ·) (c * ·) := rfl
    rw [h2, ← Measure.map_map (by fun_prop) (by fun_prop),
      ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_mul]
    change (gaussianReal (a * 0) _) ∗ (gaussianReal (c * 0) _) = _
    rw [gaussianReal_conv_gaussianReal, mul_zero, mul_zero, add_zero]
    congr 1
    refine NNReal.eq ?_
    rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_mk]
    exact hac
  have h3 := measurePreserving_pi (fun _ : Fin d => (gaussianReal 0 s).prod (gaussianReal 0 h))
    (fun _ => gaussianReal 0 s) fun _ => h1
  exact h3.comp (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin d)
    (fun _ => gaussianReal 0 s) (fun _ => gaussianReal 0 h)).symm

end PhysicsMath.Mathematics
