module

public import PhysicsMath.Mathematics.Pinsker
public import PhysicsMath.Mathematics.SphereMoments
public import PhysicsMath.Mathematics.SphereZonal

/-!
# Distributions of the orientation of rod-like molecules

The orientation of a rod is a point `n` of the unit sphere, and a phase of a liquid crystal is
described by the probability density `ρ` of `n` with respect to the surface measure. Its entropy
relative to the isotropic density `1/4π` costs the free energy `T ∫ ρ log (4πρ)`: aligned rods have
fewer orientations. Units are chosen such that `k_B = 1`.

## Physical assumptions
None; these are the definitions shared by the theories of Maier and Saupe and of Onsager.

## Main definitions
- `IsOrientationDensity`: probability densities on the sphere with finite entropy
- `isotropic`: the uniform density `1/4π`
- `alignmentCost`: `∫ ρ log (4πρ)`
- `legendreP2`: `P₂(x) = (3x² - 1)/2`

## Main results
- `alignmentCost_nonneg`, `ae_eq_isotropic_of_alignmentCost_eq_zero`
-/

@[expose] public section

open Real MeasureTheory Matrix PhysicsMath.Mathematics

namespace PhysicsMath.SoftMatter.LiquidCrystals

variable {ρ σ : Space3 → ℝ}

/-- A probability density of orientations with respect to the surface measure of the sphere, with
finite entropy. -/
structure IsOrientationDensity (ρ : Space3 → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ ρ n
  integrable : Integrable ρ (sphereMeasure 3)
  integral_eq_one : ∫ n, ρ n ∂sphereMeasure 3 = 1
  integrable_entropy : Integrable (fun n => negMulLog (ρ n)) (sphereMeasure 3)

/-- The density of the isotropic state: all orientations are equally probable. -/
noncomputable def isotropic (_ : Space3) : ℝ := (4 * π)⁻¹

/-- The free energy over `T` that the loss of orientational entropy costs,
`∫ ρ log (4πρ)`. -/
noncomputable def alignmentCost (ρ : Space3 → ℝ) : ℝ :=
  ∫ n, ρ n * log (4 * π * ρ n) ∂sphereMeasure 3

/-- The Legendre polynomial `P₂(x) = (3x² - 1)/2`. -/
noncomputable def legendreP2 (x : ℝ) : ℝ := (3 * x ^ 2 - 1) / 2

@[fun_prop]
theorem continuous_legendreP2 : Continuous legendreP2 := by
  unfold legendreP2
  fun_prop

theorem integral_isotropic : ∫ n, isotropic n ∂sphereMeasure 3 = 1 := by
  simp only [isotropic]
  rw [integral_const, sphereMeasure_three_real_univ, smul_eq_mul,
    mul_inv_cancel₀ (by positivity)]

theorem isOrientationDensity_isotropic : IsOrientationDensity isotropic :=
  ⟨fun _ => by unfold isotropic; positivity, integrable_const (4 * π)⁻¹, integral_isotropic,
    integrable_const (negMulLog (4 * π)⁻¹)⟩

theorem alignmentCost_isotropic : alignmentCost isotropic = 0 := by
  have h : (4 * π : ℝ) ≠ 0 := by positivity
  simp only [alignmentCost, isotropic, mul_inv_cancel₀ h, log_one, mul_zero, integral_zero]

/-- A density times a continuous function is integrable. -/
theorem IsOrientationDensity.integrable_mul (h : IsOrientationDensity ρ) {f : Space3 → ℝ}
    (hf : Continuous f) : Integrable (fun n => ρ n * f n) (sphereMeasure 3) := by
  have hK : IsCompact {n : Space3 | n ⬝ᵥ n = 1} := by
    refine
      (isCompact_univ_pi fun _ : Fin 3 => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const) fun n hn i _ => ?_
    have h1 : n i ^ 2 ≤ 1 := by
      have h2 : ∑ j, n j ^ 2 = 1 := by
        simp only [Set.mem_ofPred_eq, dotProduct] at hn
        simpa only [sq] using hn
      exact h2 ▸ Finset.single_le_sum (f := fun j => n j ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    exact abs_le.1 (abs_le_of_sq_le_sq (by rwa [one_pow]) zero_le_one)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  refine h.integrable.mul_bdd (c := C) hf.aestronglyMeasurable ?_
  filter_upwards [ae_dotProduct_self_eq_one (d := 3)] with n hn using hC n hn

private theorem mul_log_four_pi (x : ℝ) :
    x * log (4 * π * x) = x * (log x - log (4 * π)⁻¹) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [log_mul (by positivity) hx, log_inv]
  ring

theorem IsOrientationDensity.integrable_mul_log (h : IsOrientationDensity ρ) :
    Integrable (fun n => ρ n * log (ρ n)) (sphereMeasure 3) := by
  refine h.integrable_entropy.neg.congr (ae_of_all _ fun n => ?_)
  simp [negMulLog]

theorem IsOrientationDensity.integrable_alignmentCost (h : IsOrientationDensity ρ) :
    Integrable (fun n => ρ n * log (4 * π * ρ n)) (sphereMeasure 3) := by
  simp only [mul_log_four_pi, mul_sub]
  exact h.integrable_mul_log.sub (h.integrable.mul_const _)

/-- `alignmentCost ρ` is the entropy of `ρ` relative to the isotropic density. -/
theorem alignmentCost_eq_relative (ρ : Space3 → ℝ) :
    alignmentCost ρ
      = ∫ n, ρ n * (log (ρ n) - log (isotropic n)) ∂sphereMeasure 3 := by
  simp only [alignmentCost, mul_log_four_pi, isotropic]

private theorem integrable_relative_isotropic (h : IsOrientationDensity ρ) :
    Integrable (fun n => ρ n * (log (ρ n) - log (isotropic n))) (sphereMeasure 3) := by
  simp only [isotropic, mul_sub]
  exact h.integrable_mul_log.sub (h.integrable.mul_const _)

/-- Pinsker's inequality against the isotropic density: `(∫ |ρ - 1/4π|)² ≤ 2 ∫ ρ log (4πρ)`. -/
theorem sq_integral_abs_sub_isotropic_le (h : IsOrientationDensity ρ) :
    (∫ n, |ρ n - isotropic n| ∂sphereMeasure 3) ^ 2 ≤ 2 * alignmentCost ρ := by
  rw [alignmentCost_eq_relative]
  exact pinsker h.nonneg (fun _ => by unfold isotropic; positivity) h.integrable
    (integrable_const _) h.integral_eq_one integral_isotropic (integrable_relative_isotropic h)

theorem alignmentCost_nonneg (h : IsOrientationDensity ρ) : 0 ≤ alignmentCost ρ := by
  nlinarith [sq_integral_abs_sub_isotropic_le h,
    sq_nonneg (∫ n, |ρ n - isotropic n| ∂sphereMeasure 3)]

/-- Only the isotropic state costs no orientational entropy. -/
theorem ae_eq_isotropic_of_alignmentCost_eq_zero (h : IsOrientationDensity ρ)
    (h0 : alignmentCost ρ = 0) : ρ =ᵐ[sphereMeasure 3] isotropic := by
  rw [alignmentCost_eq_relative] at h0
  exact ae_eq_of_relativeEntropy_eq_zero h.nonneg (fun _ => by unfold isotropic; positivity)
    h.integrable (integrable_const _) h.integral_eq_one integral_isotropic
    (integrable_relative_isotropic h) h0

end PhysicsMath.SoftMatter.LiquidCrystals
