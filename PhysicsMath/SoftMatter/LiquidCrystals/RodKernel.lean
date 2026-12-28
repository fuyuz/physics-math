module

public import PhysicsMath.Mathematics.Radius
public import PhysicsMath.Mathematics.SphereZonal
public import PhysicsMath.SoftMatter.LiquidCrystals.Orientations
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# The excluded volume of thin rods as an integral kernel

The excluded volume of two thin rods with the orientations `n`, `n'` is proportional to `|n × n'|`.
This file studies the quadratic form `∬ |n × n'| f(n) g(n')` on the sphere and its action on the
constants and on the Legendre polynomial `P₂`.

## Physical assumptions
None beyond the choice of the kernel, the leading excluded volume of long thin rods
(see `ExcludedVolume.lean`).

## Main definitions
- `rodSine`: `|n × n'|`
- `rodPair`: `∬ |n × n'| f g`

## Main results
- `integral_rodSine`: `∫ |n × n'| dn' = π²`
- `integral_rodSine_mul_legendreP2`: `∫ |n × n'| P₂(n'·e) dn'/4π = -(π/32) P₂(n·e)`

## References
- L. Onsager, *The effects of shape on the interaction of colloidal particles*, Ann. N.Y. Acad.
  Sci. **51**, 627 (1949)
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics Finset

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {n m e : Space3}

/-- `|n × m|`, the sine of the angle between two rods. -/
noncomputable def rodSine (n m : Space3) : ℝ := radius (n ⨯₃ m)

/-- The double integral `∬ |n × m| f(n) g(m)`. -/
noncomputable def rodPair (f g : Space3 → ℝ) : ℝ :=
  ∫ n, ∫ m, rodSine n m * f n * g m ∂sphereMeasure 3 ∂sphereMeasure 3

theorem rodSine_nonneg (n m : Space3) : 0 ≤ rodSine n m := radius_nonneg _

@[fun_prop]
theorem continuous_rodSine : Continuous fun p : Space3 × Space3 => rodSine p.1 p.2 := by
  unfold rodSine radius radiusSq
  refine continuous_sqrt.comp (continuous_finsetSum _ fun i _ => Continuous.pow ?_ 2)
  fin_cases i <;> simp [cross_apply] <;> fun_prop

private theorem radiusSq_cross (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    radiusSq (n ⨯₃ m) = 1 - (n ⬝ᵥ m) ^ 2 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn hm
  simp only [radiusSq, Fin.sum_univ_three, cross_apply, dotProduct, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  linear_combination (m 0 * m 0 + m 1 * m 1 + m 2 * m 2) * hn + hm

/-- For unit vectors `|n × m| = √(1 - (n·m)²)`. -/
theorem rodSine_eq (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) : rodSine n m = √(1 - (m ⬝ᵥ n) ^ 2) := by
  rw [rodSine, radius, radiusSq_cross hn hm, dotProduct_comm]

theorem rodSine_le_one (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) : rodSine n m ≤ 1 := by
  rw [rodSine_eq hn hm]
  exact sqrt_le_one.2 (sub_le_self _ (sq_nonneg _))

/-- Rods are parallel or antiparallel if their excluded volume vanishes. -/
theorem eq_or_eq_neg_of_rodSine_eq_zero (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1)
    (h : rodSine n m = 0) : m = n ∨ m = -n := by
  have h1 : (n ⬝ᵥ m) ^ 2 = 1 := by
    rw [rodSine, radius_eq_zero] at h
    have := radiusSq_cross hn hm
    rw [h] at this
    simp only [radiusSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, sum_const_zero] at this
    linarith
  have h2 : (m - (n ⬝ᵥ m) • n) ⬝ᵥ (m - (n ⬝ᵥ m) • n) = 0 := by
    simp only [sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      hn, hm, dotProduct_comm m n]
    linear_combination -h1
  have h3 := sub_eq_zero.1 (dotProduct_self_eq_zero.1 h2)
  rcases sq_eq_one_iff.1 h1 with h4 | h4 <;> rw [h4] at h3
  · exact Or.inl (by rwa [one_smul] at h3)
  · exact Or.inr (by rwa [neg_one_smul] at h3)

/-- Almost every pair of orientations consists of unit vectors. -/
theorem ae_unit_pair :
    ∀ᵐ p ∂(sphereMeasure 3).prod (sphereMeasure 3), p.1 ⬝ᵥ p.1 = 1 ∧ p.2 ⬝ᵥ p.2 = 1 :=
  (Measure.quasiMeasurePreserving_fst.ae (ae_dotProduct_self_eq_one (d := 3))).and
    (Measure.quasiMeasurePreserving_snd.ae (ae_dotProduct_self_eq_one (d := 3)))

/-- The integrand of `rodPair` is integrable for integrable densities. -/
theorem integrable_rodPair {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    Integrable (fun p : Space3 × Space3 => rodSine p.1 p.2 * f p.1 * g p.2)
      ((sphereMeasure 3).prod (sphereMeasure 3)) := by
  have h := (hf.mul_prod hg).bdd_mul (c := 1) continuous_rodSine.aestronglyMeasurable (by
    filter_upwards [ae_unit_pair] with p hp
    rw [Real.norm_of_nonneg (rodSine_nonneg _ _)]
    exact rodSine_le_one hp.1 hp.2)
  simpa only [mul_assoc] using h

/-- `rodPair` as an integral over pairs. -/
theorem rodPair_eq_prod {f g : Space3 → ℝ} (hf : Integrable f (sphereMeasure 3))
    (hg : Integrable g (sphereMeasure 3)) :
    rodPair f g = ∫ p, rodSine p.1 p.2 * f p.1 * g p.2
      ∂(sphereMeasure 3).prod (sphereMeasure 3) :=
  (integral_prod _ (integrable_rodPair hf hg)).symm

/-! ### The kernel on the Legendre polynomials -/

private theorem integral_sq_mul_sqrt :
    ∫ z in (-1 : ℝ)..1, z ^ 2 * √(1 - z ^ 2) = π / 8 := by
  have h := intervalIntegral.integral_comp_mul_deriv (a := -(π / 2)) (b := π / 2)
    (f := sin) (f' := cos) (g := fun z => z ^ 2 * √(1 - z ^ 2))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (by fun_prop)
  rw [sin_neg, sin_pi_div_two] at h
  rw [← h]
  have hc : ∀ x ∈ Set.uIcc (-(π / 2)) (π / 2),
      ((fun z => z ^ 2 * √(1 - z ^ 2)) ∘ sin) x * cos x = sin x ^ 2 * cos x ^ 2 := by
    intro x hx
    rw [Set.uIcc_of_le (by linarith [pi_pos])] at hx
    have h0 := cos_nonneg_of_mem_Icc hx
    simp only [Function.comp_apply]
    rw [← cos_sq', sqrt_sq h0]
    ring
  rw [intervalIntegral.integral_congr hc, integral_sin_sq_mul_cos_sq]
  have h4 : sin (4 * (π / 2)) = 0 := by
    rw [show 4 * (π / 2) = (2 : ℕ) * π by push_cast; ring, sin_nat_mul_pi]
  rw [mul_neg, sin_neg, h4]
  ring

/-- The mean of the excluded volume over the orientations of the other rod. -/
theorem integral_rodSine (hn : n ⬝ᵥ n = 1) : ∫ m, rodSine n m ∂sphereMeasure 3 = π ^ 2 := by
  have hc : Continuous fun z : ℝ => √(1 - z ^ 2) := by fun_prop
  have h : ∫ m, rodSine n m ∂sphereMeasure 3 = ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm using rodSine_eq hn hm
  rw [h, integral_sphere_zonal hn hc, integral_sqrt_one_sub_sq]
  ring

/-- **The excluded volume acts on `P₂` with a negative eigenvalue**:
`∫ |n × n'| P₂(n'·e) dn'/4π = -(π/32) P₂(n·e)`. -/
theorem integral_rodSine_mul_legendreP2 (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1) :
    (∫ m, rodSine n m * legendreP2 (m ⬝ᵥ e) ∂sphereMeasure 3) / (4 * π)
      = -(π / 32) * legendreP2 (n ⬝ᵥ e) := by
  have hc : Continuous fun z : ℝ => √(1 - z ^ 2) := by fun_prop
  have h : ∫ m, rodSine n m * legendreP2 (m ⬝ᵥ e) ∂sphereMeasure 3
      = 3 / 2 * ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) * (m ⬝ᵥ e) ^ 2 ∂sphereMeasure 3
        - 1 / 2 * ∫ m, √(1 - (m ⬝ᵥ n) ^ 2) ∂sphereMeasure 3 := by
    have h1 : Integrable (fun m => √(1 - (m ⬝ᵥ n) ^ 2) * (m ⬝ᵥ e) ^ 2) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (by unfold dotProduct; fun_prop)
    have h2 : Integrable (fun m => √(1 - (m ⬝ᵥ n) ^ 2)) (sphereMeasure 3) :=
      integrable_sphereMeasure_of_continuous (by unfold dotProduct; fun_prop)
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (h1.const_mul _) (h2.const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with m hm
    rw [rodSine_eq hn hm, legendreP2]
    ring
  rw [h, integral_sphere_zonal_mul_sq hn e hc, integral_sphere_zonal hn hc, he,
    integral_sqrt_one_sub_sq]
  set c := n ⬝ᵥ e
  have h2 : ∫ z in (-1 : ℝ)..1, √(1 - z ^ 2) * (c ^ 2 * z ^ 2 + (1 - c ^ 2) * ((1 - z ^ 2) / 2))
      = c ^ 2 * (π / 8) + (1 - c ^ 2) / 2 * (π / 2 - π / 8) := by
    have h3 : ∀ z : ℝ, √(1 - z ^ 2) * (c ^ 2 * z ^ 2 + (1 - c ^ 2) * ((1 - z ^ 2) / 2))
        = (c ^ 2 - (1 - c ^ 2) / 2) * (z ^ 2 * √(1 - z ^ 2))
          + (1 - c ^ 2) / 2 * √(1 - z ^ 2) := fun z => by ring
    simp only [h3]
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_mul_sqrt, integral_sqrt_one_sub_sq]
    · ring
    all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _
  rw [h2, legendreP2]
  field_simp
  ring

end PhysicsMath.SoftMatter.LiquidCrystals
