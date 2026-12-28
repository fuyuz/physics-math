module

public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Products of centred Gaussian measures

A product of finitely many Gaussian measures has the density `∏ᵢ` of the one-dimensional densities,
and mixing two independent Gaussian vectors, `a v + c ξ`, gives again a Gaussian vector. Pure
probability theory; no physical assumption is used.

## Main results
- `pi_gaussianReal_eq_withDensity_prod`, `pi_gaussianReal_eq_withDensity`: arbitrary means and
  variances, and centred vectors with equal variances
- `measurePreserving_gaussian_mix`: `a v + c ξ` has variance `s` if `a² s + c² h = s`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace PhysicsMath.Mathematics

variable {κ : Type*} [Fintype κ] {v : κ → ℝ≥0} {d : ℕ}

/-- The density of a product of Gaussian measures with the means `m k` and variances `v k`. -/
theorem pi_gaussianReal_eq_withDensity_prod (m : κ → ℝ) (hv : ∀ k, v k ≠ 0) :
    Measure.pi (fun k => gaussianReal (m k) (v k))
      = volume.withDensity fun x => ENNReal.ofReal (∏ k, gaussianPDFReal (m k) (v k) (x k)) := by
  refine Measure.pi_eq fun s hs => ?_
  have hint : Integrable (fun x : κ → ℝ => ∏ k, gaussianPDFReal (m k) (v k) (x k)) :=
    Integrable.fintype_prod fun k => integrable_gaussianPDFReal (m k) (v k)
  have h1 : ∫ x in Set.univ.pi s, ∏ k, gaussianPDFReal (m k) (v k) (x k)
      = ∏ k, ∫ y in s k, gaussianPDFReal (m k) (v k) y := by
    rw [volume_pi, Measure.restrict_pi_pi]
    exact integral_fintype_prod_eq_prod (𝕜 := ℝ) (μ := fun k => volume.restrict (s k))
      (fun k => gaussianPDFReal (m k) (v k))
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hint.integrableOn
      (ae_of_all _ fun x => Finset.prod_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _), h1,
    ENNReal.ofReal_prod_of_nonneg fun k _ =>
      integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _]
  exact Finset.prod_congr rfl fun k _ => (gaussianReal_apply_eq_integral (m k) (hv k) (s k)).symm

/-- The density of a product of centred Gaussian measures. -/
theorem pi_gaussianReal_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 v)
      = volume.withDensity fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 v (x i)) :=
  pi_gaussianReal_eq_withDensity_prod (fun _ => 0) fun _ => hv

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
