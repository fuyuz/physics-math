module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import PhysicsMath.Mathematics.HermiteGaussianAverage
public import PhysicsMath.StatisticalMechanics.RenormalizationGroup.CentralLimit

/-!
# The block map near its Gaussian fixed point

Write a distribution near the normal one, `γ`, by its density `f` relative to `γ`. The block map
`(X, Y) ↦ (X + Y) / √2` then acts on densities by
`(N f)(x) = ∫ f((x+z)/√2) f((x−z)/√2) dγ(z)`, because `γ ⊗ γ` is invariant under rotations. For
`f = 1 + εv` this is `N f = 1 + ε L v + ε² N v` with the linear map `L v(x) = 2 ∫ v((x+z)/√2) dγ`.
Its eigenfunctions are the Hermite polynomials `He_n`, with the eigenvalues `2^{1 - n/2}`: the
factors by which the cumulants are multiplied (`CentralLimit.lean`).

## Physical assumptions
None.

## Main definitions
- `gaussianBlock f`, `linearizedBlock v`

## Main results
- `blockStep_withDensity`: the block map on relative densities
- `gaussianBlock_one_add`: the expansion about the fixed point `f = 1`
- `linearizedBlock_hermite`: `L He_n = 2^{1 - n/2} He_n`

## Not covered
The completeness of the Hermite polynomials and the nonlinear flow near the fixed point. A
polynomial perturbation `1 + ε He_n` is not a density for `n ≥ 1`, so the eigenvectors describe
the linearized map only.

## References
- K. G. Wilson, *Renormalization group and critical phenomena. I. Renormalization group and the
  Kadanoff scaling picture*, Phys. Rev. B 4, 3174 (1971)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Polynomial PhysicsMath.Mathematics
open scoped ENNReal

namespace PhysicsMath.StatisticalMechanics.RenormalizationGroup

/-- The density of `(X + Y) / √2` relative to the normal distribution, if `X` and `Y` are
independent with the relative density `f`. -/
noncomputable def gaussianBlock (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, f ((x + z) / √2) * f ((x - z) / √2) ∂gaussianReal 0 1

/-- The linear part of `gaussianBlock` at the fixed point `f = 1`. -/
noncomputable def linearizedBlock (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  2 * ∫ z, v ((x + z) / √2) ∂gaussianReal 0 1

/-- Rotation by 45 degrees preserves the product of two normal distributions. -/
private theorem lintegral_rotate {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ p, F ((p.1 + p.2) / √2, (p.2 - p.1) / √2) ∂(gaussianReal 0 1).prod (gaussianReal 0 1)
      = ∫⁻ p, F p ∂(gaussianReal 0 1).prod (gaussianReal 0 1) := by
  have h := IsGaussian.map_rotation_eq_self (μ := gaussianReal 0 1)
    integral_id_gaussianReal (π / 4)
  conv_rhs => rw [← h]
  rw [lintegral_map hF (by fun_prop)]
  refine lintegral_congr fun p => congrArg F ?_
  have h2 : √2 / 2 = (√2)⁻¹ := sqrt_div_self
  rw [ContinuousLinearMap.rotation_apply, cos_pi_div_four, sin_pi_div_four, h2]
  simp only [smul_eq_mul, Prod.mk.injEq]
  constructor <;> ring

/-- **The block map on relative densities.** -/
theorem blockStep_withDensity {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    [IsFiniteMeasure ((gaussianReal 0 1).withDensity g)] :
    blockStep ((gaussianReal 0 1).withDensity g) = (gaussianReal 0 1).withDensity
      fun x => ∫⁻ z, g ((x + z) / √2) * g ((x - z) / √2) ∂gaussianReal 0 1 := by
  refine Measure.ext fun s hs => ?_
  set γ := gaussianReal 0 1 with hγ
  set I : ℝ → ℝ≥0∞ := s.indicator 1 with hI
  have hIm : Measurable I := measurable_one.indicator hs
  have hs' : ∀ ν : Measure ℝ, ν s = ∫⁻ x, I x ∂ν := fun ν => (lintegral_indicator_one hs).symm
  have hsum : Measurable fun p : ℝ × ℝ => (p.1 + p.2) / √2 := by fun_prop
  set F : ℝ × ℝ → ℝ≥0∞ := fun p => I p.1 * (g ((p.1 + p.2) / √2) * g ((p.1 - p.2) / √2)) with hF
  have hFm : Measurable F :=
    (hIm.comp measurable_fst).mul ((hg.comp (by fun_prop)).mul (hg.comp (by fun_prop)))
  have hlhs : (blockStep (γ.withDensity g)) s
      = ∫⁻ p, F ((p.1 + p.2) / √2, (p.2 - p.1) / √2) ∂γ.prod γ := by
    rw [blockStep, Measure.conv, Measure.map_map (by fun_prop) (by fun_prop),
      prod_withDensity hg hg, hs', lintegral_map hIm (by fun_prop)]
    simp only [Function.comp_apply]
    have hm1 : Measurable fun z : ℝ × ℝ => g z.1 * g z.2 :=
      (hg.comp measurable_fst).mul (hg.comp measurable_snd)
    have hm2 : Measurable fun z : ℝ × ℝ => I ((z.1 + z.2) / √2) := hIm.comp hsum
    rw [lintegral_withDensity_eq_lintegral_mul _ hm1 hm2]
    refine lintegral_congr fun p => ?_
    have h2 : √2 * √2 = 2 := mul_self_sqrt zero_le_two
    have h0 : √2 ≠ 0 := by positivity
    have e1 : ((p.1 + p.2) / √2 + (p.2 - p.1) / √2) / √2 = p.2 := by
      rw [← add_div, div_div, h2]; ring
    have e2 : ((p.1 + p.2) / √2 - (p.2 - p.1) / √2) / √2 = p.1 := by
      rw [← sub_div, div_div, h2]; ring
    simp only [hF, e1, e2, Pi.mul_apply]
    ring
  rw [hlhs, lintegral_rotate hFm, lintegral_prod _ hFm.aemeasurable,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  refine lintegral_congr fun x => ?_
  have h : Measurable fun z => g ((x + z) / √2) * g ((x - z) / √2) :=
    (hg.comp (by fun_prop)).mul (hg.comp (by fun_prop))
  simp only [hF]
  rw [lintegral_const_mul _ h]
  by_cases hx : x ∈ s <;> simp [hI, hx, hγ]

/-- For a bounded density the block map is `gaussianBlock`. -/
theorem blockStep_withDensity_ofReal {f : ℝ → ℝ} (hf : Measurable f) (h0 : ∀ x, 0 ≤ f x)
    {M : ℝ} (hM : ∀ x, f x ≤ M) :
    blockStep ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (f x))
      = (gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (gaussianBlock f x) := by
  have hb : ∀ x, ‖f x‖ ≤ M := fun x => by rw [norm_eq_abs, abs_of_nonneg (h0 x)]; exact hM x
  have : IsFiniteMeasure ((gaussianReal 0 1).withDensity fun x => ENNReal.ofReal (f x)) :=
    isFiniteMeasure_withDensity_ofReal
      (Integrable.of_bound hf.aestronglyMeasurable M (.of_forall hb)).hasFiniteIntegral
  rw [blockStep_withDensity hf.ennreal_ofReal]
  refine congrArg _ (funext fun x => ?_)
  have hi : Integrable (fun z => f ((x + z) / √2) * f ((x - z) / √2)) (gaussianReal 0 1) := by
    refine Integrable.of_bound ((hf.comp (by fun_prop)).mul
      (hf.comp (by fun_prop))).aestronglyMeasurable (M * M) (.of_forall fun z => ?_)
    rw [norm_mul]
    exact mul_le_mul (hb _) (hb _) (norm_nonneg _) ((norm_nonneg _).trans (hb 0))
  rw [gaussianBlock, ofReal_integral_eq_lintegral_ofReal hi
    (.of_forall fun z => mul_nonneg (h0 _) (h0 _))]
  exact lintegral_congr fun z => (ENNReal.ofReal_mul (h0 _)).symm

/-- **The expansion about the fixed point**: `N(1 + εv) = 1 + ε L v + ε² N v`. -/
theorem gaussianBlock_one_add {v : ℝ → ℝ} (ε x : ℝ)
    (h1 : Integrable (fun z => v ((x + z) / √2)) (gaussianReal 0 1))
    (h2 : Integrable (fun z => v ((x + z) / √2) * v ((x - z) / √2)) (gaussianReal 0 1)) :
    gaussianBlock (fun y => 1 + ε * v y) x
      = 1 + ε * linearizedBlock v x + ε ^ 2 * gaussianBlock v x := by
  have hneg : (gaussianReal 0 1).map (fun z => -z) = gaussianReal 0 1 := by
    rw [gaussianReal_map_neg, neg_zero]
  have hmp : MeasurePreserving (MeasurableEquiv.neg ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨(MeasurableEquiv.neg ℝ).measurable, hneg⟩
  have h1' : Integrable (fun z => v ((x - z) / √2)) (gaussianReal 0 1) :=
    (hmp.integrable_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding).2 h1
  have hsym : ∫ z, v ((x - z) / √2) ∂gaussianReal 0 1
      = ∫ z, v ((x + z) / √2) ∂gaussianReal 0 1 :=
    hmp.integral_comp (MeasurableEquiv.neg ℝ).measurableEmbedding fun z => v ((x + z) / √2)
  have e : (fun z => (1 + ε * v ((x + z) / √2)) * (1 + ε * v ((x - z) / √2)))
      = fun z => 1 + ε * v ((x + z) / √2) + ε * v ((x - z) / √2)
        + ε ^ 2 * (v ((x + z) / √2) * v ((x - z) / √2)) := by
    funext z; ring
  have i1 := (integrable_const (μ := gaussianReal 0 1) (1 : ℝ)).fun_add (h1.const_mul ε)
  have i2 := i1.fun_add (h1'.const_mul ε)
  rw [gaussianBlock, e, integral_add i2 (h2.const_mul _), integral_add i1 (h1'.const_mul ε),
    integral_add (integrable_const _) (h1.const_mul ε), integral_const_mul, integral_const_mul,
    integral_const_mul, hsym, linearizedBlock, gaussianBlock]
  simp only [integral_const, probReal_univ, one_smul]
  ring

/-- **The eigenvectors of the linearized map**: `L He_n = 2^{1 - n/2} He_n`. -/
theorem linearizedBlock_hermite (n : ℕ) (x : ℝ) :
    linearizedBlock (fun y => ((hermite n).map (Int.castRingHom ℝ)).eval y) x
      = (2 : ℝ) ^ (1 - (n : ℝ) / 2) * ((hermite n).map (Int.castRingHom ℝ)).eval x := by
  have h : ((√2)⁻¹) ^ 2 + ((√2)⁻¹) ^ 2 = 1 := by
    rw [inv_pow, sq_sqrt zero_le_two]
    norm_num
  have e : ∀ z : ℝ, (x + z) / √2 = (√2)⁻¹ * x + (√2)⁻¹ * z := fun z => by ring
  have h2 : (2 : ℝ) * (√2)⁻¹ ^ n = 2 ^ (1 - (n : ℝ) / 2) := by
    rw [sqrt_eq_rpow, ← rpow_neg zero_le_two, ← rpow_mul_natCast zero_le_two, rpow_sub two_pos,
      rpow_one, div_eq_mul_inv (2 : ℝ) ((2 : ℝ) ^ ((n : ℝ) / 2)), ← rpow_neg zero_le_two]
    ring_nf
  simp only [linearizedBlock, e]
  rw [integral_hermite_mul_add h, ← mul_assoc, h2]

end PhysicsMath.StatisticalMechanics.RenormalizationGroup
